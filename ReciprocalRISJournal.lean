import Mathlib

/-!
# When Is Reciprocal RIS Optimal?

Formalization of the results of *When Is Reciprocal RIS Optimal?* (M. Nerini, J. Vidal Alegría,
Z. Wu, B. Clerckx).

## Setting

`𝒰` is the set of `M × M` unitary matrices (`unitaryGroup (Fin M) ℂ`) and `Ū` the set of passive
matrices, `Θᴴ Θ ⪯ I` (`passiveSet (Fin M)`, where `A ≤ B` means that `B - A` is positive
semi-definite), i.e. the feasible scattering matrices of a lossless and of a passive non-reciprocal
RIS. The corresponding reciprocal RISs are those with a symmetric scattering matrix (`Θ.IsSymm`,
i.e. `Θᵀ = Θ`). `cj A` is the entrywise complex conjugate `A*` of a matrix `A`, and
`Φ S_II Θ = (I - Θ S_II)⁻¹ Θ`. Metrics are arbitrary real-valued functions. As in the paper, their
maximum is assumed to be attained, which is an explicit hypothesis of the results.

Most results hold for both lossless and passive RIS with the same proof. They are proved once for
any set `𝒜` of feasible scattering matrices with the properties in `IsFeasible`, which both `𝒰`
and `Ū` have (`isFeasible_unitaryGroup` and `isFeasible_passiveSet`, by Lemmas 1, 2 and 3). The
last section, `ReciprocalRISJournal.Paper`, restates every numbered result in the setting of the
paper.

## Main results

* **Lemma 1** (`exists_unitary_mul_eq_iff`): there is `Θ ∈ 𝒰` with `Θ X = Y` if and only if
  `Xᴴ X = Yᴴ Y`.
* **Lemma 2** (`exists_symmUnitary_mul_eq_iff`): there is a symmetric `Θ ∈ 𝒰` with `Θ X = Y` if
  and only if `Xᴴ X = Yᴴ Y` and `Xᵀ Y` is symmetric.
* **Lemma 3** (`exists_passive_mul_eq_iff` and `exists_symmPassive_mul_eq_iff`): the same for
  `Θ ∈ Ū`, with `Yᴴ Y ⪯ Xᴴ X` in place of `Xᴴ X = Yᴴ Y`.
* **Lemma 4** (`image_Φ_mul_eq`): with mutual coupling, the matrices `Φ(Θ) S_IT` are those of the
  form `L² S_IIᴴ S_IT + L Θ̃ H̃_T` of an equivalent system without mutual coupling.
* **Definitions 1 and 3** (`ReciprocalPerformsAsNonReciprocal`, with `𝒜 = 𝒰` and `𝒜 = Ū`),
  **Definition 2** (`ReciprocalPerformsAsNonReciprocalWithPrecoding`), and **Definition 4**
  (`ReciprocalPerformsAsNonReciprocalMC`).
* **Propositions 1 and 7** (`reciprocalPerformsAsNonReciprocal_iff`) and **Corollary 1**
  (`reciprocalPerformsAsNonReciprocal_of_rank_eq_one`).
* **Propositions 2 and 3** (`forall_reciprocalPerformsAsNonReciprocal_iff` and
  `forall_reciprocalPerformsAsNonReciprocal_channel_iff`).
* **Proposition 4** (`reciprocalPerformsAsNonReciprocalWithPrecoding_iff`) and **Corollary 2**
  (`reciprocalPerformsAsNonReciprocalWithPrecoding_of_rank_eq_one`).
* **Propositions 5 and 6** (`forall_reciprocalPerformsAsNonReciprocalWithPrecoding_iff` and
  `forall_reciprocalPerformsAsNonReciprocalWithPrecoding_channel_iff`).
* **Proposition 8** (`reciprocalPerformsAsNonReciprocalMC_iff`).
* **Proposition 9** (`forall_reciprocalPerformsAsNonReciprocalMC_iff` and
  `forall_reciprocalPerformsAsNonReciprocalMC_channel_iff`).

The remarks of the paper that extend these results are formalized as well: metrics of the form
`f(H_R Θ)` (`reciprocalPerformsAsNonReciprocalRx_iff`,
`reciprocalPerformsAsNonReciprocalRx_of_rank_eq_one` and
`forall_reciprocalPerformsAsNonReciprocalRx_iff`), metrics of the whole channel
(`reciprocalPerformsAsNonReciprocal_channel_of_rank_eq_one`), receive combining
(`reciprocalPerformsAsNonReciprocalWithCombining_iff`), and, with mutual coupling, metrics of the
form `f(S_RI Φ(Θ))`, precoding, single-stream transmission, receive combining, and Propositions 5
and 6 (Section VI-D). Since the results are proved for any feasible `𝒜`, they also hold for passive
RIS, with and without mutual coupling (Sections V-B and VI-D).

## Hypotheses

* "For every metric" ranges over all metrics whose maximum is attained.
* Propositions 5 and 6 assume `K ≥ 1` streams (`K ≠ 0`), which is implicit in the paper.
* In Section VI, the assumption `‖S_II‖ < 1` enters through the positive definiteness of
  `I - S_IIᴴ S_II` (`posDef_one_sub_of_norm_lt_one`), and Lemma 4 holds for any Hermitian square
  root `L` of `(I - S_IIᴴ S_II)⁻¹`, in particular the positive definite one.

## Proofs

The proofs follow the paper, with the following differences.

* **Lemma 1.** For every `v`, `‖X v‖² = vᴴ Xᴴ X v = vᴴ Yᴴ Y v = ‖Y v‖²`, so `X v ↦ Y v` is a
  well-defined linear isometry from `range X` into `ℂ^M`. It extends to a linear isometry of the
  whole space (`LinearIsometry.extend`), whose matrix is the required unitary `Θ`.
* **Lemma 2.** The two conditions say that `[X, Ȳ]` and `[Y, X̄]` have the same Gram matrix, so
  Lemma 1 gives a unitary `Θ` with `Θ X = Y` and `Θ Ȳ = X̄`. Let `W = range X + range Ȳ`, let the
  columns of `E` be an orthonormal basis of `Wᗮ`, and let `P = I - E Eᴴ`. Then
  `Θ' = Θ P + Ē Eᴴ` is unitary, symmetric and satisfies `Θ' X = Y`.
* **Lemma 3.** The lossless (and reciprocal) network has `M + K` ports instead of `2M`, and the
  wave `W` absorbed by the loads is any square root `Wᴴ W = Xᴴ X - Yᴴ Y`.
* **Necessity parts of Propositions 2, 3, 5 and 6.** Since `H_R H_T* ≠ 0`, some unit vectors `e`
  in the range of `H_T` and `w` in the row space of `H_R` have `eᵀ w ≠ 0`. Take unit vectors
  `f ⊥ e` in the range of `H_T` and `w' ⊥ w` in the row space of `H_R`, which exist since both
  ranks are at least two. Lemma 1 gives `Θ₀ ∈ 𝒰` with `Θ₀ f = w` and `Θ₀ e = ±w'`, with the sign
  chosen so that `eᵀ Θ₀ f ≠ fᵀ Θ₀ e`. As in Step 3 of the proof of Proposition 3, every passive `Θ`
  with `H_R Θ H_T = H_R Θ₀ H_T` satisfies `Θ e = Θ₀ e` and `Θ f = Θ₀ f`, so `Θ` is not symmetric.
  This construction also gives Propositions 2 and 5 (with `H_R = I`). It avoids the SVDs, the
  assumption `r_T ≤ r_R` in Proposition 3, and the measure-zero argument in Proposition 6, where
  the precoder `F₀ = [a, b, 0]` with `H_T a = e` and `H_T b = f` is explicit.
* **Proposition 8** follows directly from Step 1 of the proof of Lemma 4 and Lemma 2.
  **Proposition 9** follows from Lemma 4 and Propositions 2 and 3, as in the paper.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace ReciprocalRISJournal


/-! ## Section II: lossless reciprocal and non-reciprocal RIS -/

section General

variable {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-! ### Lemma 1 -/

omit [DecidableEq m] in
/-- `‖X v‖² = vᴴ (Xᴴ X) v`, as an inner product identity. -/
lemma inner_toEuclideanLin_self (X : Matrix m k ℂ) (v : EuclideanSpace ℂ k) :
    inner ℂ (toEuclideanLin X v) (toEuclideanLin X v) =
      inner ℂ v (toEuclideanLin (Xᴴ * X) v) := by
  classical
  rw [toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

omit [DecidableEq m] in
/-- If `Xᴴ X = Yᴴ Y` then `‖X v‖ = ‖Y v‖` for every `v`. -/
lemma norm_eq_of_gram_eq {X Y : Matrix m k ℂ} (h : Xᴴ * X = Yᴴ * Y) (v : EuclideanSpace ℂ k) :
    ‖toEuclideanLin X v‖ = ‖toEuclideanLin Y v‖ := by
  have h2 : ‖toEuclideanLin X v‖ ^ 2 = ‖toEuclideanLin Y v‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ,
      inner_toEuclideanLin_self, inner_toEuclideanLin_self, h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

omit [Fintype k] [DecidableEq k] in
/-- **Lemma 1.** There is a unitary `Θ` with `Θ X = Y` if and only if `Xᴴ X = Yᴴ Y`. -/
theorem exists_unitary_mul_eq_iff [Finite k] (X Y : Matrix m k ℂ) :
    (∃ Θ ∈ unitaryGroup m ℂ, Θ * X = Y) ↔ Xᴴ * X = Yᴴ * Y := by
  have := Fintype.ofFinite k
  classical
  constructor
  · rintro ⟨Θ, hΘ, rfl⟩
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Θᴴ, ← star_eq_conjTranspose,
      (mem_unitaryGroup_iff').1 hΘ, Matrix.one_mul]
  · intro h
    set f := toEuclideanLin X
    set g := toEuclideanLin Y
    -- `ker f ≤ ker g`
    have hker : LinearMap.ker f ≤ LinearMap.ker g := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← norm_eq_zero, ← norm_eq_of_gram_eq h, hv, norm_zero]
    -- the map `X v ↦ Y v` on `range X`
    let L₀ : LinearMap.range f →ₗ[ℂ] EuclideanSpace ℂ m :=
      (LinearMap.ker f).liftQ g hker ∘ₗ f.quotKerEquivRange.symm.toLinearMap
    have hL₀ : ∀ v, L₀ ⟨f v, LinearMap.mem_range_self f v⟩ = g v := fun v ↦ by
      simp [L₀, LinearMap.quotKerEquivRange_symm_apply_image]
    let L : LinearMap.range f →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
      { toLinearMap := L₀
        norm_map' := by
          rintro ⟨_, v, rfl⟩
          rw [hL₀, ← norm_eq_of_gram_eq h]
          rfl }
    -- extend to an isometry `T` of the whole space; its matrix is `Θ`
    let T := L.extend.toLinearIsometryEquiv rfl
    refine ⟨toEuclideanLin.symm T.toLinearEquiv.toLinearMap,
      T.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun _ ℂ) (EuclideanSpace.basisFun _ ℂ), ?_⟩
    refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    rw [toLpLin_mul_same, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
    change L.extend (f v) = g v
    exact (L.extend_apply ⟨f v, LinearMap.mem_range_self f v⟩).trans (hL₀ v)

end General

/-! ### Entrywise complex conjugate -/

/-- Entrywise complex conjugate `Ā` of a matrix. -/
def cj {m k : Type} (A : Matrix m k ℂ) : Matrix m k ℂ :=
  A.map (starRingEnd ℂ)

section cj

variable {m k n : Type} [Fintype k]

lemma cj_mul (A : Matrix m k ℂ) (B : Matrix k n ℂ) : cj (A * B) = cj A * cj B :=
  Matrix.map_mul

omit [Fintype k]

@[simp] lemma cj_cj (A : Matrix m k ℂ) : cj (cj A) = A := by ext; simp [cj]
@[simp] lemma conjTranspose_cj (A : Matrix m k ℂ) : (cj A)ᴴ = Aᵀ := by ext; simp [cj]
@[simp] lemma transpose_cj (A : Matrix m k ℂ) : (cj A)ᵀ = Aᴴ := by ext; simp [cj]
@[simp] lemma cj_conjTranspose (A : Matrix m k ℂ) : cj Aᴴ = Aᵀ := by ext; simp [cj]
@[simp] lemma cj_transpose (A : Matrix m k ℂ) : cj Aᵀ = Aᴴ := by ext; simp [cj]
@[simp] lemma cj_zero : cj (0 : Matrix m k ℂ) = 0 := by ext; simp [cj]
@[simp] lemma cj_one [DecidableEq m] : cj (1 : Matrix m m ℂ) = 1 := by
  ext; simp [cj, Matrix.one_apply]
@[simp] lemma conjTranspose_transpose_eq_cj (A : Matrix m k ℂ) : Aᵀᴴ = cj A := by ext; simp [cj]
@[simp] lemma transpose_conjTranspose_eq_cj (A : Matrix m k ℂ) : Aᴴᵀ = cj A := by ext; simp [cj]

end cj

section General

variable {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- The transpose of a unitary matrix is unitary. -/
lemma transpose_mem_unitaryGroup {Θ : Matrix m m ℂ} (hΘ : Θ ∈ unitaryGroup m ℂ) :
    Θᵀ ∈ unitaryGroup m ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_transpose_eq_cj,
    ← cj_conjTranspose, ← cj_mul, ← star_eq_conjTranspose, (mem_unitaryGroup_iff).1 hΘ, cj_one]

/-! ### Lemma 2 -/

omit [Fintype k] [DecidableEq k] in
/-- **Lemma 2.** There is a symmetric unitary `Θ` with `Θ X = Y` if and only if `Xᴴ X = Yᴴ Y` and
`Xᵀ Y` is symmetric. -/
theorem exists_symmUnitary_mul_eq_iff [Finite k] (X Y : Matrix m k ℂ) :
    (∃ Θ ∈ unitaryGroup m ℂ, Θ.IsSymm ∧ Θ * X = Y) ↔
      Xᴴ * X = Yᴴ * Y ∧ (Xᵀ * Y).IsSymm := by
  have := Fintype.ofFinite k
  classical
  constructor
  · rintro ⟨Θ, hΘu, hΘs, rfl⟩
    refine ⟨(exists_unitary_mul_eq_iff X (Θ * X)).1 ⟨Θ, hΘu, rfl⟩, ?_⟩
    simp only [IsSymm, transpose_mul, transpose_transpose, hΘs.eq, Matrix.mul_assoc]
  · rintro ⟨hu, hs⟩
    -- Step 1: a unitary `Θ` with `Θ X = Y` and `Θ Ȳ = X̄`, from Lemma 1 applied to
    -- `[X, Ȳ]` and `[Y, X̄]`.
    obtain ⟨Θ, hΘu, hΘX, hΘY⟩ : ∃ Θ ∈ unitaryGroup m ℂ, Θ * X = Y ∧ Θ * cj Y = cj X := by
      have h3 : Yᵀ * X = Xᵀ * Y := by rw [← hs.eq, transpose_mul, transpose_transpose]
      have h1 : Xᴴ * cj Y = Yᴴ * cj X := by
        rw [← cj_transpose X, ← cj_transpose Y, ← cj_mul, ← cj_mul, h3]
      have h2 : Yᵀ * cj Y = Xᵀ * cj X := by
        rw [← cj_conjTranspose X, ← cj_conjTranspose Y, ← cj_mul, ← cj_mul, hu]
      have hgram : (fromCols X (cj Y))ᴴ * fromCols X (cj Y) =
          (fromCols Y (cj X))ᴴ * fromCols Y (cj X) := by
        simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
          conjTranspose_cj]
        rw [hu, h1, h2, h3]
      obtain ⟨Θ, hΘu, hΘ⟩ := (exists_unitary_mul_eq_iff _ _).2 hgram
      rw [mul_fromCols, fromCols_ext_iff] at hΘ
      exact ⟨Θ, hΘu, hΘ⟩
    -- Step 2: a matrix `E` whose columns are an orthonormal basis of `Wᗮ`, `W = range X + range Ȳ`
    obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (EuclideanSpace ℂ m),
        W = LinearMap.range (toEuclideanLin X) ⊔ LinearMap.range (toEuclideanLin (cj Y)) :=
      ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, Module.finrank ℂ Wᗮ = p := ⟨_, rfl⟩
    let b : OrthonormalBasis (Fin p) ℂ Wᗮ := (stdOrthonormalBasis ℂ Wᗮ).reindex (finCongr hp)
    let J := Wᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
    obtain ⟨E, hJ⟩ : ∃ E : Matrix m (Fin p) ℂ, toEuclideanLin E = J.toLinearMap :=
      ⟨_, LinearEquiv.apply_symm_apply _ _⟩
    have hE1 : Eᴴ * E = 1 := by
      apply toEuclideanLin.injective
      refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
      rw [toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint, hJ,
        LinearMap.adjoint_inner_right, LinearIsometry.coe_toLinearMap,
        LinearIsometry.inner_map_map, toLpLin_one, LinearMap.id_apply]
    have hEW : ∀ A : Matrix m k ℂ, LinearMap.range (toEuclideanLin A) ≤ W → Eᴴ * A = 0 := by
      intro A hA
      apply toEuclideanLin.injective
      refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
      rw [toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint, hJ,
        LinearMap.adjoint_inner_right, map_zero, LinearMap.zero_apply, inner_zero_right]
      exact Submodule.inner_left_of_mem_orthogonal (hA (LinearMap.mem_range_self _ v))
        (b.repr.symm w).2
    have hEX : Eᴴ * X = 0 := hEW X (hW ▸ le_sup_left)
    have hEY : Eᴴ * cj Y = 0 := hEW (cj Y) (hW ▸ le_sup_right)
    -- the columns of `X`, `Ȳ` and `E` span `ℂ^M`
    have hspan : ∀ {N : Type} [Fintype N] (D : Matrix N m ℂ),
        D * X = 0 → D * cj Y = 0 → D * E = 0 → D = 0 := by
      intro N _ D h1 h2 h3
      classical
      have key : ∀ {L : Type} [Fintype L] [DecidableEq L] (A : Matrix m L ℂ) v,
          toEuclideanLin D (toEuclideanLin A v) = toEuclideanLin (D * A) v := by
        intro L _ _ A v; rw [toLpLin_mul_same]; rfl
      have hWk : W ≤ LinearMap.ker (toEuclideanLin D) := by
        rw [hW]
        refine sup_le ?_ ?_ <;> rintro _ ⟨v, rfl⟩
        · rw [LinearMap.mem_ker, key, h1, map_zero, LinearMap.zero_apply]
        · rw [LinearMap.mem_ker, key, h2, map_zero, LinearMap.zero_apply]
      have hWp : Wᗮ ≤ LinearMap.ker (toEuclideanLin D) := by
        intro u hu
        rw [LinearMap.mem_ker]
        have hu' : J (b.repr ⟨u, hu⟩) = u := by simp [J]
        calc toEuclideanLin D u = toEuclideanLin D (toEuclideanLin E (b.repr ⟨u, hu⟩)) := by
              rw [hJ, LinearIsometry.coe_toLinearMap, hu']
          _ = 0 := by rw [key, h3, map_zero, LinearMap.zero_apply]
      have htop : (⊤ : Submodule ℂ (EuclideanSpace ℂ m)) ≤ LinearMap.ker (toEuclideanLin D) := by
        rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)]
        exact sup_le hWk hWp
      have hD : toEuclideanLin D = 0 := LinearMap.ext fun v ↦
        (LinearMap.mem_ker.mp (htop Submodule.mem_top)).trans (LinearMap.zero_apply v).symm
      exact toEuclideanLin.injective (hD.trans (map_zero _).symm)
    -- Step 3: `Θ' = Θ P + Ē Eᴴ`, where `P = I - E Eᴴ` projects onto `W`
    obtain ⟨P, hP⟩ : ∃ P, P = 1 - E * Eᴴ := ⟨_, rfl⟩
    have hPh : Pᴴ = P := by
      rw [hP, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    have hPE : P * E = 0 := by
      rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE1, Matrix.mul_one, sub_self]
    have hEP : Eᴴ * P = 0 := by
      rw [← hPh, ← conjTranspose_mul, hPE, conjTranspose_zero]
    have hPP : P * P = P := by
      nth_rewrite 1 [hP]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hEP, Matrix.mul_zero, sub_zero]
    have hPA : ∀ A : Matrix m k ℂ, Eᴴ * A = 0 → P * A = A := by
      intro A hA
      rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hA, Matrix.mul_zero, sub_zero]
    have hΘ1 : Θᴴ * Θ = 1 := by
      rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').1 hΘu
    have hΘX' : Θᴴ * Y = X := by rw [← hΘX, ← Matrix.mul_assoc, hΘ1, Matrix.one_mul]
    have hΘY' : Θᴴ * cj X = cj Y := by rw [← hΘY, ← Matrix.mul_assoc, hΘ1, Matrix.one_mul]
    have hEcE : Eᵀ * cj E = 1 := by rw [← cj_conjTranspose, ← cj_mul, hE1, cj_one]
    have hK : Eᵀ * Θ * P = 0 := by
      apply hspan
      · rw [Matrix.mul_assoc, hPA X hEX, Matrix.mul_assoc, hΘX, ← cj_conjTranspose E, ← cj_cj Y,
          ← cj_mul, hEY, cj_zero]
      · rw [Matrix.mul_assoc, hPA _ hEY, Matrix.mul_assoc, hΘY, ← cj_conjTranspose E, ← cj_mul,
          hEX, cj_zero]
      · rw [Matrix.mul_assoc, hPE, Matrix.mul_zero]
    have hK' : P * Θᴴ * cj E = 0 := by
      simpa [conjTranspose_mul, hPh, Matrix.mul_assoc] using congrArg conjTranspose hK
    have hsym : Pᵀ * Θᵀ = Θ * P := by
      have hPt : Pᵀ = cj P := by rw [← cj_conjTranspose, hPh]
      have hΘt : Θᵀ = cj Θᴴ := (cj_conjTranspose Θ).symm
      rw [← sub_eq_zero]
      apply hspan
      · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPA X hEX, hΘX, hPt, hΘt, ← cj_cj X,
          ← cj_mul, hΘY', ← cj_mul, hPA _ hEY, cj_cj, sub_self]
      · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPA _ hEY, hΘY, hPt, hΘt, ← cj_mul,
          hΘX', ← cj_mul, hPA X hEX, sub_self]
      · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPE, Matrix.mul_zero, sub_zero, hPt,
          hΘt, ← cj_cj E, ← cj_mul, ← cj_mul, ← Matrix.mul_assoc, hK', cj_zero]
    refine ⟨Θ * P + cj E * Eᴴ, ?_, ?_, ?_⟩
    · rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      have : (Θ * P + cj E * Eᴴ)ᴴ * (Θ * P + cj E * Eᴴ) =
          P * (Θᴴ * Θ) * P + P * Θᴴ * cj E * Eᴴ + E * (Eᵀ * Θ * P) + E * (Eᵀ * cj E) * Eᴴ := by
        simp only [conjTranspose_add, conjTranspose_mul, hPh, conjTranspose_conjTranspose,
          conjTranspose_cj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
      rw [this, hΘ1, hK, hK', hEcE]
      simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
      rw [hPP, hP, sub_add_cancel]
    · simp only [IsSymm, transpose_add, transpose_mul, transpose_conjTranspose_eq_cj, transpose_cj,
        hsym]
    · simp only [Matrix.add_mul, Matrix.mul_assoc, hPA X hEX, hΘX, hEX, Matrix.mul_zero, add_zero]

/-- For `K = 1`, a symmetric unitary `Θ` can map any vector `x` to any vector `y` with the same
norm, exactly as a unitary `Θ` (remark after Lemma 2). -/
theorem exists_symmUnitary_mul_eq_iff_of_single (X Y : Matrix m (Fin 1) ℂ) :
    (∃ Θ ∈ unitaryGroup m ℂ, Θ.IsSymm ∧ Θ * X = Y) ↔ Xᴴ * X = Yᴴ * Y := by
  rw [exists_symmUnitary_mul_eq_iff]
  exact and_iff_left (IsSymm.ext fun i j ↦ by rw [Subsingleton.elim i j])

/-! ## Section V-A: passive reciprocal and non-reciprocal RIS -/

/-! ### Lemma 3 -/

/-- The set `Ū` of feasible scattering matrices of a passive (lossless or lossy) RIS,
`Θᴴ Θ ⪯ I`, where `⪯` is the Loewner order (`A ≤ B` means that `B - A` is positive
semi-definite). -/
def passiveSet (m : Type) [Fintype m] [DecidableEq m] : Set (Matrix m m ℂ) :=
  {Θ : Matrix m m ℂ | Θᴴ * Θ ≤ 1}

lemma unitary_subset_passiveSet : (unitaryGroup m ℂ : Set (Matrix m m ℂ)) ⊆ passiveSet m := by
  intro Θ hΘ
  change Θᴴ * Θ ≤ 1
  rw [← star_eq_conjTranspose, (mem_unitaryGroup_iff').1 hΘ]

/-- The upper-left block of a unitary matrix is passive. -/
lemma toBlocks₁₁_mem_passiveSet {Θ : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    (hΘ : Θ ∈ unitaryGroup (m ⊕ k) ℂ) : Θ.toBlocks₁₁ ∈ passiveSet m := by
  have h1 : Θᴴ * Θ = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').1 hΘ
  have h2 := congrArg toBlocks₁₁ h1
  rw [← fromBlocks_toBlocks Θ, fromBlocks_conjTranspose, fromBlocks_multiply,
    ← fromBlocks_one] at h2
  simp only [toBlocks_fromBlocks₁₁] at h2
  change Θ.toBlocks₁₁ᴴ * Θ.toBlocks₁₁ ≤ 1
  rw [le_iff, ← h2, add_sub_cancel_left]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq m] [DecidableEq k] in
/-- If `Yᴴ Y ⪯ Xᴴ X`, then `[X; 0]` and `[Y; W]` have the same Gram matrix for some `W`, so that
`W` absorbs the power difference `Xᴴ X - Yᴴ Y = Wᴴ W`. -/
lemma exists_gram_eq_fromRows (X Y : Matrix m k ℂ) (h : Yᴴ * Y ≤ Xᴴ * X) :
    ∃ W : Matrix k k ℂ, (fromRows X (0 : Matrix k k ℂ))ᴴ * fromRows X (0 : Matrix k k ℂ) =
      (fromRows Y W)ᴴ * fromRows Y W := by
  classical
  obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (le_iff.1 h).nonneg
  refine ⟨W, ?_⟩
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_zero, Matrix.zero_mul, add_zero]
  rw [star_eq_conjTranspose] at hW
  rw [← hW, add_sub_cancel]

omit [DecidableEq m] [DecidableEq k] in
/-- The upper-left block of a matrix `Θ` with `Θ [X; 0] = [Y; W]` maps `X` to `Y`. -/
lemma toBlocks₁₁_mul_eq {X Y : Matrix m k ℂ} {W : Matrix k k ℂ} {Θ : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    (h : Θ * fromRows X (0 : Matrix k k ℂ) = fromRows Y W) : Θ.toBlocks₁₁ * X = Y := by
  rw [← fromBlocks_toBlocks Θ, fromBlocks_mul_fromRows, fromRows_ext_iff] at h
  simpa using h.1

omit [Fintype k] [DecidableEq k] in
/-- **Lemma 3(a).** There is a passive `Θ` (`Θᴴ Θ ⪯ I`) with `Θ X = Y` if and only if
`Yᴴ Y ⪯ Xᴴ X`. -/
theorem exists_passive_mul_eq_iff [Finite k] (X Y : Matrix m k ℂ) :
    (∃ Θ ∈ passiveSet m, Θ * X = Y) ↔ Yᴴ * Y ≤ Xᴴ * X := by
  have := Fintype.ofFinite k
  classical
  constructor
  · rintro ⟨Θ, hΘ, rfl⟩
    have : Xᴴ * X - (Θ * X)ᴴ * (Θ * X) = Xᴴ * (1 - Θᴴ * Θ) * X := by
      rw [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [le_iff, this]
    exact (le_iff.1 hΘ).conjTranspose_mul_mul_same X
  · intro h
    obtain ⟨W, hW⟩ := exists_gram_eq_fromRows X Y h
    obtain ⟨Θ, hΘ, hΘX⟩ := (exists_unitary_mul_eq_iff _ _).2 hW
    exact ⟨Θ.toBlocks₁₁, toBlocks₁₁_mem_passiveSet hΘ, toBlocks₁₁_mul_eq hΘX⟩

omit [Fintype k] [DecidableEq k] in
/-- **Lemma 3(b).** There is a passive symmetric `Θ` with `Θ X = Y` if and only if
`Yᴴ Y ⪯ Xᴴ X` and `Xᵀ Y` is symmetric. -/
theorem exists_symmPassive_mul_eq_iff [Finite k] (X Y : Matrix m k ℂ) :
    (∃ Θ ∈ passiveSet m, Θ.IsSymm ∧ Θ * X = Y) ↔ Yᴴ * Y ≤ Xᴴ * X ∧ (Xᵀ * Y).IsSymm := by
  have := Fintype.ofFinite k
  classical
  constructor
  · rintro ⟨Θ, hΘ, hΘs, rfl⟩
    refine ⟨(exists_passive_mul_eq_iff X (Θ * X)).1 ⟨Θ, hΘ, rfl⟩, ?_⟩
    simp only [IsSymm, transpose_mul, transpose_transpose, hΘs.eq, Matrix.mul_assoc]
  · rintro ⟨h, hs⟩
    obtain ⟨W, hW⟩ := exists_gram_eq_fromRows X Y h
    obtain ⟨Θ, hΘ, hΘs, hΘX⟩ := (exists_symmUnitary_mul_eq_iff _ _).2
      ⟨hW, by simpa [transpose_fromRows, fromCols_mul_fromRows] using hs⟩
    refine ⟨Θ.toBlocks₁₁, toBlocks₁₁_mem_passiveSet hΘ, IsSymm.ext fun i j ↦ ?_,
      toBlocks₁₁_mul_eq hΘX⟩
    exact congrFun (congrFun hΘs.eq (Sum.inl i)) (Sum.inl j)

/-- The transpose of a passive matrix is passive. -/
lemma transpose_mem_passiveSet {Θ : Matrix m m ℂ} (hΘ : Θ ∈ passiveSet m) :
    Θᵀ ∈ passiveSet m := by
  obtain ⟨W, hW⟩ := exists_gram_eq_fromRows (1 : Matrix m m ℂ) Θ
    (by rw [conjTranspose_one, Matrix.one_mul]; exact hΘ)
  obtain ⟨Θ', hΘ', hΘ'X⟩ := (exists_unitary_mul_eq_iff _ _).2 hW
  have h11 : Θ'.toBlocks₁₁ = Θ := by simpa using toBlocks₁₁_mul_eq hΘ'X
  have h := toBlocks₁₁_mem_passiveSet (transpose_mem_unitaryGroup hΘ')
  have ht : Θ'ᵀ.toBlocks₁₁ = Θᵀ := by rw [← h11]; rfl
  rwa [ht] at h

/-! ### Rank-one matrices -/

omit [Fintype m] [DecidableEq m] [DecidableEq k] in
/-- A matrix of rank at most one is an outer product: `H = a bᵀ`. -/
lemma exists_eq_outer_of_rank_le_one (H : Matrix m k ℂ) (hH : H.rank ≤ 1) :
    ∃ (a : m → ℂ) (b : k → ℂ), ∀ i j, H i j = a i * b j := by
  classical
  rw [Matrix.rank, finrank_le_one_iff] at hH
  obtain ⟨v, hv⟩ := hH
  choose c hc using fun j ↦ hv ⟨H.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨v, c, fun i j ↦ ?_⟩
  have := congrArg (fun w : LinearMap.range H.mulVecLin ↦ (w : m → ℂ) i) (hc j)
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mulVecLin_apply,
    mulVec_single_one, col_apply] at this
  rw [← this, mul_comm]

omit [DecidableEq m] [DecidableEq k] in
/-- If `rank H ≤ 1`, then `Hᵀ A H = (aᵀ A a) b bᵀ` is symmetric for every `A`. -/
lemma isSymm_transpose_mul_mul_of_rank_le_one (H : Matrix m k ℂ) (hH : H.rank ≤ 1)
    (A : Matrix m m ℂ) : (Hᵀ * A * H).IsSymm := by
  obtain ⟨a, b, hab⟩ := exists_eq_outer_of_rank_le_one H hH
  refine IsSymm.ext fun p q ↦ ?_
  simp only [transpose_apply, Matrix.mul_apply, hab, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end General

/-! ## Feasible sets and conditions for a given metric (Sections III-A, IV-A and V-B) -/

section GivenMetric

variable {M NT NR K : ℕ}

/-! ### Feasible sets -/

/-- The properties of a set `𝒜` of feasible scattering matrices of a non-reciprocal RIS that are
used in this file. The set of feasible scattering matrices of the corresponding reciprocal RIS
is `{Θ ∈ 𝒜 | Θ.IsSymm}`. Here `rel` describes which matrices `Θ X` can be produced: `Θ X = Y`
for some `Θ ∈ 𝒜` if and only if `rel (Xᴴ X - Yᴴ Y)`, and additionally with `Θ` symmetric if and
only if `Xᵀ Y` is also symmetric. Both the lossless sets (`𝒰`, `rel D := D = 0`, by Lemmas 1
and 2) and the passive sets (`Ū`, `rel D := D ⪰ 0`, by Lemma 3) have these properties
(`isFeasible_unitaryGroup` and `isFeasible_passiveSet`), so all results stated for a feasible
`𝒜` hold for both lossless and passive RIS. -/
structure IsFeasible (𝒜 : Set (Matrix (Fin M) (Fin M) ℂ))
    (rel : ∀ K : ℕ, Matrix (Fin K) (Fin K) ℂ → Prop) : Prop where
  unitary_subset : (unitaryGroup (Fin M) ℂ : Set (Matrix (Fin M) (Fin M) ℂ)) ⊆ 𝒜
  subset_passiveSet : 𝒜 ⊆ passiveSet (Fin M)
  transpose_mem : ∀ Θ ∈ 𝒜, Θᵀ ∈ 𝒜
  exists_mul_eq_iff {K : ℕ} (X Y : Matrix (Fin M) (Fin K) ℂ) :
    (∃ Θ ∈ 𝒜, Θ * X = Y) ↔ rel K (Xᴴ * X - Yᴴ * Y)
  exists_symm_mul_eq_iff {K : ℕ} (X Y : Matrix (Fin M) (Fin K) ℂ) :
    (∃ Θ ∈ 𝒜, Θ.IsSymm ∧ Θ * X = Y) ↔ rel K (Xᴴ * X - Yᴴ * Y) ∧ (Xᵀ * Y).IsSymm

/-- Lossless RIS: `𝒰` is feasible, by Lemmas 1 and 2. -/
theorem isFeasible_unitaryGroup :
    IsFeasible (unitaryGroup (Fin M) ℂ : Set (Matrix (Fin M) (Fin M) ℂ)) (fun _ D ↦ D = 0) where
  unitary_subset := subset_rfl
  subset_passiveSet := unitary_subset_passiveSet
  transpose_mem _ h := transpose_mem_unitaryGroup h
  exists_mul_eq_iff X Y := (exists_unitary_mul_eq_iff X Y).trans sub_eq_zero.symm
  exists_symm_mul_eq_iff X Y :=
    (exists_symmUnitary_mul_eq_iff X Y).trans (and_congr_left' sub_eq_zero.symm)

/-- Passive RIS: `Ū` is feasible, by Lemma 3. -/
theorem isFeasible_passiveSet : IsFeasible (passiveSet (Fin M)) (fun _ D ↦ D.PosSemidef) where
  unitary_subset := unitary_subset_passiveSet
  subset_passiveSet := subset_rfl
  transpose_mem _ h := transpose_mem_passiveSet h
  exists_mul_eq_iff X Y := exists_passive_mul_eq_iff X Y
  exists_symm_mul_eq_iff X Y := exists_symmPassive_mul_eq_iff X Y

/-- A RIS with scattering matrix `Θ` that acts on the signals through the matrix `R Θ` (`R Θ = Θ`
without mutual coupling, and `R Θ = Φ(Θ)` with mutual coupling, see Section VI, or their
transposes for metrics of the form `f(H_R Θ)`) can be replaced by a reciprocal RIS producing the
same `R Θ X` whenever `Xᵀ (R Θ) X` is symmetric, and `R Θ` is symmetric when `Θ` is. -/
def Reproduces (𝒜 : Set (Matrix (Fin M) (Fin M) ℂ))
    (R : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  (∀ Θ ∈ 𝒜, Θ.IsSymm → (R Θ).IsSymm) ∧
    ∀ Θ ∈ 𝒜, ∀ {K : ℕ} (X : Matrix (Fin M) (Fin K) ℂ), (Xᵀ * R Θ * X).IsSymm →
      ∃ Θs ∈ 𝒜, Θs.IsSymm ∧ R Θs * X = R Θ * X

variable {𝒜 : Set (Matrix (Fin M) (Fin M) ℂ)} {rel : ∀ K : ℕ, Matrix (Fin K) (Fin K) ℂ → Prop}

/-- `Xᵀ Θ X` is symmetric when `Θ` is. -/
lemma isSymm_transpose_mul_mul {K : ℕ} {Θ : Matrix (Fin M) (Fin M) ℂ} (hΘ : Θ.IsSymm)
    (X : Matrix (Fin M) (Fin K) ℂ) : (Xᵀ * Θ * X).IsSymm := by
  simp only [IsSymm, transpose_mul, transpose_transpose, hΘ.eq, Matrix.mul_assoc]

/-- Without mutual coupling, a feasible RIS reproduces `Θ X` (Lemma 2, or Lemma 3(b)). -/
theorem IsFeasible.reproduces (h𝒜 : IsFeasible 𝒜 rel) : Reproduces 𝒜 id := by
  refine ⟨fun _ _ h ↦ h, fun Θ hΘ K X hX ↦ ?_⟩
  have hrel := (h𝒜.exists_mul_eq_iff X (Θ * X)).1 ⟨Θ, hΘ, rfl⟩
  exact (h𝒜.exists_symm_mul_eq_iff X (Θ * X)).2 ⟨hrel, by simpa [Matrix.mul_assoc] using hX⟩

/-- A feasible RIS reproduces `Θᵀ X`, since feasible sets are closed under transposition. -/
theorem IsFeasible.reproduces_transpose (h𝒜 : IsFeasible 𝒜 rel) : Reproduces 𝒜 transpose := by
  refine ⟨fun _ _ h ↦ h.transpose, fun Θ hΘ K X hX ↦ ?_⟩
  obtain ⟨Θs, hΘs, hΘss, hX'⟩ := h𝒜.reproduces.2 Θᵀ (h𝒜.transpose_mem Θ hΘ) X hX
  exact ⟨Θs, hΘs, hΘss, by simpa [hΘss.eq] using hX'⟩

/-! ### Reciprocal RIS performs as non-reciprocal RIS for a given metric -/

/-- If the metric `F(Θ)` depends on `Θ` only through `R Θ X`, then some reciprocal RIS is optimal
if and only if some optimal non-reciprocal RIS `Θ⋆` makes `Xᵀ (R Θ⋆) X` symmetric. This is the
common form of Propositions 1, 7 and 8 and of their analogues. -/
theorem exists_symm_isMaxOn_iff {R : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hR : Reproduces 𝒜 R) {N : ℕ} (X : Matrix (Fin M) (Fin N) ℂ)
    (F : Matrix (Fin M) (Fin M) ℂ → ℝ) (hF : ∀ Θ Θ', R Θ * X = R Θ' * X → F Θ = F Θ') :
    (∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn F 𝒜 Θ) ↔
      ∃ Θ ∈ 𝒜, IsMaxOn F 𝒜 Θ ∧ (Xᵀ * R Θ * X).IsSymm := by
  constructor
  · rintro ⟨Θ, hΘ, hΘs, hmax⟩
    exact ⟨Θ, hΘ, hmax, isSymm_transpose_mul_mul (hR.1 Θ hΘ hΘs) X⟩
  · rintro ⟨Θ, hΘ, hmax, hsym⟩
    obtain ⟨Θs, hΘs, hΘss, hX⟩ := hR.2 Θ hΘ X hsym
    refine ⟨Θs, hΘs, hΘss, fun Θ' hΘ' ↦ ?_⟩
    change F Θ' ≤ F Θs
    rw [hF Θs Θ hX]
    exact hmax hΘ'

/-- The version of `exists_symm_isMaxOn_iff` for a joint optimization over `Θ ∈ 𝒜` and `F ∈ 𝓕`,
where the metric depends on `Θ` only through `R Θ X φ(F)`. This is the common form of
Proposition 4 and of its analogues. -/
theorem exists_symm_isMaxOn_prod_iff {R : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hR : Reproduces 𝒜 R) {N L : ℕ} (X : Matrix (Fin M) (Fin N) ℂ) {β : Type*} (𝓕 : Set β)
    (φ : β → Matrix (Fin N) (Fin L) ℂ) (G : Matrix (Fin M) (Fin M) ℂ × β → ℝ)
    (hG : ∀ Θ Θ' F, R Θ * X * φ F = R Θ' * X * φ F → G (Θ, F) = G (Θ', F)) :
    (∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ 𝓕, IsMaxOn G (𝒜 ×ˢ 𝓕) (Θ, F)) ↔
      ∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn G (𝒜 ×ˢ 𝓕) (Θ, F) ∧ ((φ F)ᵀ * Xᵀ * R Θ * X * φ F).IsSymm := by
  constructor
  · rintro ⟨Θ, hΘ, hΘs, F, hF, hmax⟩
    refine ⟨Θ, hΘ, F, hF, hmax, ?_⟩
    simpa [Matrix.mul_assoc] using isSymm_transpose_mul_mul (hR.1 Θ hΘ hΘs) (X * φ F)
  · rintro ⟨Θ, hΘ, F, hF, hmax, hsym⟩
    obtain ⟨Θs, hΘs, hΘss, hX⟩ := hR.2 Θ hΘ (X * φ F)
      (by simpa [transpose_mul, Matrix.mul_assoc] using hsym)
    refine ⟨Θs, hΘs, hΘss, F, hF, fun p hp ↦ ?_⟩
    change G p ≤ G (Θs, F)
    rw [hG Θs Θ F (by simpa [Matrix.mul_assoc] using hX)]
    exact hmax hp

/-- If `rank X ≤ 1`, then `Xᵀ (R Θ) X` is always symmetric, so some reciprocal RIS is optimal
whenever an optimal non-reciprocal RIS exists. This is the common form of Corollary 1 and its
analogues. -/
theorem exists_symm_isMaxOn_of_rank_le_one {R : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hR : Reproduces 𝒜 R) {N : ℕ} (X : Matrix (Fin M) (Fin N) ℂ) (hX : X.rank ≤ 1)
    (F : Matrix (Fin M) (Fin M) ℂ → ℝ) (hF : ∀ Θ Θ', R Θ * X = R Θ' * X → F Θ = F Θ')
    (hopt : ∃ Θ ∈ 𝒜, IsMaxOn F 𝒜 Θ) : ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn F 𝒜 Θ :=
  let ⟨Θ, hΘ, hmax⟩ := hopt
  (exists_symm_isMaxOn_iff hR X F hF).2
    ⟨Θ, hΘ, hmax, isSymm_transpose_mul_mul_of_rank_le_one X hX (R Θ)⟩

/-! ### Definition 1, Proposition 1, and Corollary 1 (with Definition 3 and Proposition 7) -/

/-- **Definition 1** (`𝒜 = 𝒰`, lossless RIS) and **Definition 3** (`𝒜 = Ū`, passive RIS).
Reciprocal RIS performs as non-reciprocal RIS for the metric `f(Θ H_T)` when some optimal
non-reciprocal RIS is reciprocal, i.e. some symmetric `Θ⋆ ∈ 𝒜` maximizes `f(Θ H_T)` over `𝒜`.
This is `f(Θ⋆ H_T) = max_{Θ ∈ 𝒜} f(Θ H_T)` with `Θ⋆` reciprocal, as in the paper. -/
def ReciprocalPerformsAsNonReciprocal (𝒜 : Set (Matrix (Fin M) (Fin M) ℂ))
    (f : Matrix (Fin M) (Fin NT) ℂ → ℝ) (HT : Matrix (Fin M) (Fin NT) ℂ) : Prop :=
  ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (Θ * HT)) 𝒜 Θ

/-- **Proposition 1** (`𝒜 = 𝒰`) and **Proposition 7** (`𝒜 = Ū`). Reciprocal RIS performs as
non-reciprocal RIS if and only if there exists an optimal non-reciprocal RIS `Θ⋆ ∈ 𝒜` for which
the round-trip channel `H_Tᵀ Θ⋆ H_T` is symmetric. -/
theorem reciprocalPerformsAsNonReciprocal_iff (h𝒜 : IsFeasible 𝒜 rel)
    (f : Matrix (Fin M) (Fin NT) ℂ → ℝ) (HT : Matrix (Fin M) (Fin NT) ℂ) :
    ReciprocalPerformsAsNonReciprocal 𝒜 f HT ↔
      ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (Θ * HT)) 𝒜 Θ ∧ (HTᵀ * Θ * HT).IsSymm :=
  exists_symm_isMaxOn_iff h𝒜.reproduces HT _ fun _ _ h ↦ by simp only [id] at h; rw [h]

/-- **Corollary 1.** If `rank H_T = 1`, then reciprocal RIS performs as non-reciprocal RIS
(provided an optimal non-reciprocal RIS exists). -/
theorem reciprocalPerformsAsNonReciprocal_of_rank_eq_one (h𝒜 : IsFeasible 𝒜 rel)
    (f : Matrix (Fin M) (Fin NT) ℂ → ℝ) (HT : Matrix (Fin M) (Fin NT) ℂ) (hHT : HT.rank = 1)
    (hopt : ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (Θ * HT)) 𝒜 Θ) :
    ReciprocalPerformsAsNonReciprocal 𝒜 f HT :=
  exists_symm_isMaxOn_of_rank_le_one h𝒜.reproduces HT hHT.le _
    (fun _ _ h ↦ by simp only [id] at h; rw [h]) hopt

/-! ### Metrics of the form `f(H_R Θ)` and `f(H_R Θ H_T)` -/

/-- Analogue of **Definition 1** for metrics of the form `f(H_R Θ)`, with `H_R ∈ ℂ^{N_R×M}`. -/
def ReciprocalPerformsAsNonReciprocalRx (𝒜 : Set (Matrix (Fin M) (Fin M) ℂ))
    (f : Matrix (Fin NR) (Fin M) ℂ → ℝ) (HR : Matrix (Fin NR) (Fin M) ℂ) : Prop :=
  ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (HR * Θ)) 𝒜 Θ

/-- `H_R Θ = H_R Θ'` follows from `Θᵀ H_Rᵀ = Θ'ᵀ H_Rᵀ`. -/
lemma mul_eq_of_transpose {Θ Θ' : Matrix (Fin M) (Fin M) ℂ} {HR : Matrix (Fin NR) (Fin M) ℂ}
    (h : Θᵀ * HRᵀ = Θ'ᵀ * HRᵀ) : HR * Θ = HR * Θ' := by
  simpa using congrArg transpose h

/-- Analogue of **Proposition 1** for metrics of the form `f(H_R Θ)`: reciprocal RIS performs as
non-reciprocal RIS if and only if there exists an optimal non-reciprocal RIS `Θ⋆` for which the
round-trip channel `H_R Θ⋆ H_Rᵀ` from the receiving antennas back to themselves is symmetric. -/
theorem reciprocalPerformsAsNonReciprocalRx_iff (h𝒜 : IsFeasible 𝒜 rel)
    (f : Matrix (Fin NR) (Fin M) ℂ → ℝ) (HR : Matrix (Fin NR) (Fin M) ℂ) :
    ReciprocalPerformsAsNonReciprocalRx 𝒜 f HR ↔
      ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (HR * Θ)) 𝒜 Θ ∧ (HR * Θ * HRᵀ).IsSymm := by
  rw [ReciprocalPerformsAsNonReciprocalRx, exists_symm_isMaxOn_iff h𝒜.reproduces_transpose HRᵀ _
    fun _ _ h ↦ by rw [mul_eq_of_transpose h]]
  refine exists_congr fun Θ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [transpose_transpose, ← isSymm_transpose_iff (A := HR * Θ * HRᵀ)]
  simp [Matrix.mul_assoc]

/-- Analogue of **Corollary 1** for metrics of the form `f(H_R Θ)`: if `rank H_R = 1`, then
reciprocal RIS performs as non-reciprocal RIS (provided an optimal non-reciprocal RIS exists). -/
theorem reciprocalPerformsAsNonReciprocalRx_of_rank_eq_one (h𝒜 : IsFeasible 𝒜 rel)
    (f : Matrix (Fin NR) (Fin M) ℂ → ℝ) (HR : Matrix (Fin NR) (Fin M) ℂ) (hHR : HR.rank = 1)
    (hopt : ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (HR * Θ)) 𝒜 Θ) :
    ReciprocalPerformsAsNonReciprocalRx 𝒜 f HR :=
  exists_symm_isMaxOn_of_rank_le_one h𝒜.reproduces_transpose HRᵀ (by rw [rank_transpose, hHR])
    _ (fun _ _ h ↦ by rw [mul_eq_of_transpose h]) hopt

/-- For metrics of the channel `H = H_RT + H_R Θ H_T` (or any metric of `H_R Θ H_T`), if
`rank H_T = 1` or `rank H_R = 1`, then reciprocal RIS performs as non-reciprocal RIS (provided an
optimal non-reciprocal RIS exists). In particular, single-user SISO, SIMO and MISO systems never
benefit from non-reciprocal RIS. -/
theorem reciprocalPerformsAsNonReciprocal_channel_of_rank_eq_one (h𝒜 : IsFeasible 𝒜 rel)
    (h : Matrix (Fin NR) (Fin NT) ℂ → ℝ) (HRT : Matrix (Fin NR) (Fin NT) ℂ)
    (HR : Matrix (Fin NR) (Fin M) ℂ) (HT : Matrix (Fin M) (Fin NT) ℂ)
    (hrank : HT.rank = 1 ∨ HR.rank = 1)
    (hopt : ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ h (HRT + HR * Θ * HT)) 𝒜 Θ) :
    ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ h (HRT + HR * Θ * HT)) 𝒜 Θ := by
  rcases hrank with hHT | hHR
  · exact exists_symm_isMaxOn_of_rank_le_one h𝒜.reproduces HT hHT.le _
      (fun _ _ h ↦ by simp only [id] at h; rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]) hopt
  · exact exists_symm_isMaxOn_of_rank_le_one h𝒜.reproduces_transpose HRᵀ
      (by rw [rank_transpose, hHR]) _ (fun _ _ h ↦ by rw [mul_eq_of_transpose h]) hopt

/-! ### Definition 2, Proposition 4, and Corollary 2 -/

/-- **Definition 2.** Reciprocal RIS performs as non-reciprocal RIS in the presence of precoding,
for the metric `g(F, Θ H_T F)` and the set `𝓕 ⊆ ℂ^{N_T×K}` of feasible precoders, when some
optimal pair `(Θ⋆, F⋆) ∈ 𝒜 × 𝓕` has a reciprocal RIS `Θ⋆`. -/
def ReciprocalPerformsAsNonReciprocalWithPrecoding (𝒜 : Set (Matrix (Fin M) (Fin M) ℂ))
    (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (HT : Matrix (Fin M) (Fin NT) ℂ) (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ)) : Prop :=
  ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ 𝓕,
    IsMaxOn (fun p ↦ g p.2 (p.1 * HT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)

/-- **Proposition 4.** Reciprocal RIS performs as non-reciprocal RIS in the presence of precoding
if and only if there exists an optimal pair of non-reciprocal RIS `Θ⋆` and precoder `F⋆` for which
the round-trip channel `F⋆ᵀ H_Tᵀ Θ⋆ H_T F⋆` seen by the transmitted streams is symmetric. -/
theorem reciprocalPerformsAsNonReciprocalWithPrecoding_iff (h𝒜 : IsFeasible 𝒜 rel)
    (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (HT : Matrix (Fin M) (Fin NT) ℂ) (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ)) :
    ReciprocalPerformsAsNonReciprocalWithPrecoding 𝒜 g HT 𝓕 ↔
      ∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (p.1 * HT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F) ∧
        (Fᵀ * HTᵀ * Θ * HT * F).IsSymm :=
  exists_symm_isMaxOn_prod_iff h𝒜.reproduces HT 𝓕 id _ fun _ _ _ h ↦ by
    simp only [id] at h; simp only [h]

/-- **Corollary 2.** If there exists an optimal pair of non-reciprocal RIS `Θ⋆` and precoder `F⋆`
with `rank F⋆ = 1`, i.e. single-stream transmission is optimal, then reciprocal RIS performs as
non-reciprocal RIS in the presence of precoding. -/
theorem reciprocalPerformsAsNonReciprocalWithPrecoding_of_rank_eq_one (h𝒜 : IsFeasible 𝒜 rel)
    (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (HT : Matrix (Fin M) (Fin NT) ℂ) (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
    (hopt : ∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕,
      IsMaxOn (fun p ↦ g p.2 (p.1 * HT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F) ∧ F.rank = 1) :
    ReciprocalPerformsAsNonReciprocalWithPrecoding 𝒜 g HT 𝓕 := by
  obtain ⟨Θ, hΘ, F, hF, hmax, hrank⟩ := hopt
  refine (reciprocalPerformsAsNonReciprocalWithPrecoding_iff h𝒜 g HT 𝓕).2
    ⟨Θ, hΘ, F, hF, hmax, ?_⟩
  simpa [Matrix.mul_assoc] using
    isSymm_transpose_mul_mul_of_rank_le_one F hrank.le (HTᵀ * Θ * HT)

/-- Analogue of **Proposition 4** for receive combining: if the receiving antennas use a combiner
`G ∈ 𝒢 ⊆ ℂ^{K×N_R}` and the metric is `g(G, G H_R Θ)`, then reciprocal RIS performs as
non-reciprocal RIS if and only if some optimal pair `(Θ⋆, G⋆)` makes `G⋆ H_R Θ⋆ H_Rᵀ G⋆ᵀ`
symmetric. -/
theorem reciprocalPerformsAsNonReciprocalWithCombining_iff (h𝒜 : IsFeasible 𝒜 rel)
    (g : Matrix (Fin K) (Fin NR) ℂ → Matrix (Fin K) (Fin M) ℂ → ℝ)
    (HR : Matrix (Fin NR) (Fin M) ℂ) (𝒢 : Set (Matrix (Fin K) (Fin NR) ℂ)) :
    (∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ G ∈ 𝒢, IsMaxOn (fun p ↦ g p.2 (p.2 * HR * p.1)) (𝒜 ×ˢ 𝒢) (Θ, G)) ↔
      ∃ Θ ∈ 𝒜, ∃ G ∈ 𝒢, IsMaxOn (fun p ↦ g p.2 (p.2 * HR * p.1)) (𝒜 ×ˢ 𝒢) (Θ, G) ∧
        (G * HR * Θ * HRᵀ * Gᵀ).IsSymm := by
  rw [exists_symm_isMaxOn_prod_iff h𝒜.reproduces_transpose HRᵀ 𝒢 transpose _
    fun Θ Θ' G h ↦ ?_]
  · refine exists_congr fun Θ ↦ and_congr_right fun _ ↦ exists_congr fun G ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [← isSymm_transpose_iff (A := G * HR * Θ * HRᵀ * Gᵀ)]
    simp [Matrix.mul_assoc]
  · have := congrArg transpose h
    simp only [transpose_mul, transpose_transpose] at this
    simp only [Matrix.mul_assoc] at this ⊢
    rw [this]

end GivenMetric

/-! ## Conditions for every metric (Sections III-B and IV-B) -/

section EveryMetric

variable {M NT NR K : ℕ}
variable {𝒜 : Set (Matrix (Fin M) (Fin M) ℂ)} {rel : ∀ K : ℕ, Matrix (Fin K) (Fin K) ℂ → Prop}

/-! ### Auxiliary results for the conditions for every metric -/

lemma rank_pos_of_ne_zero {m n : Type} [Finite m] [Fintype n] {A : Matrix m n ℂ}
    (hA : A ≠ 0) : 0 < A.rank := by
  classical
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  exact hA (by ext i j; simpa using congrFun (LinearMap.congr_fun h (Pi.single j 1)) i)

lemma two_le_rank {m n : Type} [Finite m] [Fintype n] {A : Matrix m n ℂ}
    (hA : A ≠ 0) (h1 : A.rank ≠ 1) : 2 ≤ A.rank := by
  have := rank_pos_of_ne_zero hA
  omega

lemma cj_ne_zero {m n : Type} {A : Matrix m n ℂ} (hA : A ≠ 0) : cj A ≠ 0 :=
  fun h ↦ hA (by rw [← cj_cj A, h, cj_zero])

section negSqDist

open scoped Matrix.Norms.Frobenius

variable {m n : Type} [Fintype m] [Fintype n]

/-- The metric `-‖Z - Z₀‖_F²` used in the proofs of the necessity parts of Propositions 2, 3, 5
and 6. It is continuous, nonpositive, and zero exactly at `Z = Z₀`. -/
noncomputable def negSqDist (Z₀ Z : Matrix m n ℂ) : ℝ :=
  -‖Z - Z₀‖ ^ 2

lemma negSqDist_nonpos (Z₀ Z : Matrix m n ℂ) : negSqDist Z₀ Z ≤ 0 :=
  neg_nonpos.2 (sq_nonneg _)

@[simp] lemma negSqDist_self (Z₀ : Matrix m n ℂ) : negSqDist Z₀ Z₀ = 0 := by
  simp [negSqDist]

lemma eq_of_negSqDist_nonneg {Z₀ Z : Matrix m n ℂ} (h : 0 ≤ negSqDist Z₀ Z) : Z = Z₀ := by
  have h2 : ‖Z - Z₀‖ ^ 2 = 0 := le_antisymm (neg_nonneg.1 h) (sq_nonneg _)
  rwa [pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at h2

end negSqDist

/-- If `Y = H_Rᴴ A` has the same Gram matrix as `X`, then every passive `Θ` with
`H_R Θ X = H_R Y` satisfies `Θ X = Y`: the part of `Θ X - Y` orthogonal to the row space of `H_R`
would require additional power. -/
lemma mul_eq_of_mul_eq {m k n : Type} [Fintype m] [DecidableEq m] [Finite k] [Fintype n]
    (HR : Matrix n m ℂ) {X Y : Matrix m k ℂ} {A : Matrix n k ℂ}
    (hgram : Xᴴ * X = Yᴴ * Y) (hY : Y = HRᴴ * A) {Θ : Matrix m m ℂ} (hΘ : Θ ∈ passiveSet m)
    (h : HR * (Θ * X) = HR * Y) : Θ * X = Y := by
  set D := Θ * X - Y with hD
  have hHD : HR * D = 0 := by rw [hD, Matrix.mul_sub, h, sub_self]
  have hYD : Yᴴ * D = 0 := by
    rw [hY, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hHD,
      Matrix.mul_zero]
  have hDY : Dᴴ * Y = 0 := by
    rw [← conjTranspose_conjTranspose Y, ← conjTranspose_mul, hYD, conjTranspose_zero]
  have hΘX : Θ * X = Y + D := by rw [hD, add_sub_cancel]
  have hle : (Θ * X)ᴴ * (Θ * X) ≤ Xᴴ * X :=
    (exists_passive_mul_eq_iff X (Θ * X)).1 ⟨Θ, hΘ, rfl⟩
  rw [hΘX, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hYD, hDY,
    add_zero, zero_add, hgram] at hle
  have h0 : Dᴴ * D = 0 :=
    le_antisymm ((add_le_iff_nonpos_right _).1 hle) (posSemidef_conjTranspose_mul_self D).nonneg
  rw [conjTranspose_mul_self_eq_zero] at h0
  rw [hΘX, h0, add_zero]

/-- Two orthonormal vectors of `ℂ^m`, as the columns of an `m × 2` matrix, have Gram matrix `I`. -/
lemma gram_eq_one_of_orthonormal {m : Type} [Fintype m] (u : Fin 2 → EuclideanSpace ℂ m)
    (hu : Orthonormal ℂ u) : (Matrix.of fun i c ↦ u c i)ᴴ * (Matrix.of fun i c ↦ u c i) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 hu a b,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- If `rank H_T ≥ 2`, `rank H_R ≥ 2` and `H_R H_T* ≠ 0`, then there are two orthonormal vectors
`X = H_T C` in the range of `H_T` and two orthonormal vectors `Y = H_Rᴴ A` in the row space of
`H_R` such that `Xᵀ Y` is not symmetric. -/
lemma exists_orthonormal_not_isSymm (HT : Matrix (Fin M) (Fin NT) ℂ)
    (HR : Matrix (Fin NR) (Fin M) ℂ) (hT : 2 ≤ HT.rank) (hR : 2 ≤ HR.rank)
    (h : HR * cj HT ≠ 0) :
    ∃ (C : Matrix (Fin NT) (Fin 2) ℂ) (Y : Matrix (Fin M) (Fin 2) ℂ)
      (A : Matrix (Fin NR) (Fin 2) ℂ),
      (HT * C)ᴴ * (HT * C) = Yᴴ * Y ∧ Y = HRᴴ * A ∧ ¬ ((HT * C)ᵀ * Y).IsSymm := by
  classical
  -- orthonormal bases of the range `V` of `H_T` and of the row space `W` of `H_R`
  set V := LinearMap.range (toEuclideanLin HT)
  set W := LinearMap.range (toEuclideanLin HRᴴ)
  have hV : 2 ≤ Module.finrank ℂ V := by
    have e : HT.rank = Module.finrank ℂ V := HT.rank_eq_finrank_range_toLin
      (EuclideanSpace.basisFun _ ℂ).toBasis (EuclideanSpace.basisFun _ ℂ).toBasis
    omega
  have hW : 2 ≤ Module.finrank ℂ W := by
    have e : HRᴴ.rank = Module.finrank ℂ W := HRᴴ.rank_eq_finrank_range_toLin
      (EuclideanSpace.basisFun _ ℂ).toBasis (EuclideanSpace.basisFun _ ℂ).toBasis
    rw [rank_conjTranspose] at e
    omega
  let bV := stdOrthonormalBasis ℂ V
  let bW := stdOrthonormalBasis ℂ W
  -- the bilinear pairing `vᵀ w` does not vanish on `V × W`, since `H_R H_T* ≠ 0`
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, (bV i : EuclideanSpace ℂ (Fin M)).ofLp ⬝ᵥ
      (bW j : EuclideanSpace ℂ (Fin M)).ofLp ≠ 0 := by
    by_contra! hzero
    let B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ
      (fun v w ↦ (v : EuclideanSpace ℂ (Fin M)).ofLp ⬝ᵥ (w : EuclideanSpace ℂ (Fin M)).ofLp)
      (fun _ _ _ ↦ by simp [add_dotProduct]) (fun _ _ _ ↦ by simp [smul_dotProduct])
      (fun _ _ _ ↦ by simp [dotProduct_add]) (fun _ _ _ ↦ by simp [dotProduct_smul])
    have hB : B = 0 := LinearMap.ext_basis bV.toBasis bW.toBasis fun i j ↦ by
      simpa [B] using hzero i j
    refine h (Matrix.ext fun r c ↦ ?_)
    have hv : toEuclideanLin HT (EuclideanSpace.single c 1) ∈ V := LinearMap.mem_range_self _ _
    have hw : toEuclideanLin HRᴴ (EuclideanSpace.single r 1) ∈ W := LinearMap.mem_range_self _ _
    have h0 := LinearMap.congr_fun₂ hB ⟨_, hv⟩ ⟨_, hw⟩
    have key : (HR * cj HT) r c = star ((toEuclideanLin HT (EuclideanSpace.single c 1)).ofLp ⬝ᵥ
        (toEuclideanLin HRᴴ (EuclideanSpace.single r 1)).ofLp) := by
      simp [Matrix.mul_apply, cj, dotProduct, toLpLin_apply, star_sum, mul_comm]
    rw [key]
    simp only [B, LinearMap.mk₂_apply, LinearMap.zero_apply] at h0
    rw [h0, star_zero]
    rfl
  -- two more basis vectors
  have : Nontrivial (Fin (Module.finrank ℂ V)) := Fin.nontrivial_iff_two_le.2 hV
  have : Nontrivial (Fin (Module.finrank ℂ W)) := Fin.nontrivial_iff_two_le.2 hW
  obtain ⟨i₁, hi⟩ := exists_ne i₀
  obtain ⟨j₁, hj⟩ := exists_ne j₀
  -- `X = [e, f]` with `e = bV i₀`, `f = bV i₁`, and `Y = [s w', w]` with `w = bW j₀`,
  -- `w' = bW j₁`, and `s = ±1` chosen so that `fᵀ (s w') ≠ eᵀ w`
  let u : Fin 2 → EuclideanSpace ℂ (Fin M) := fun c ↦ bV (![i₀, i₁] c)
  let w : Fin 2 → EuclideanSpace ℂ (Fin M) := fun c ↦ bW (![j₁, j₀] c)
  have hu : Orthonormal ℂ u := (bV.orthonormal.comp_linearIsometry V.subtypeₗᵢ).comp _
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [hi, hi.symm])
  have hw : Orthonormal ℂ w := (bW.orthonormal.comp_linearIsometry W.subtypeₗᵢ).comp _
    (by intro a b; fin_cases a <;> fin_cases b <;> simp [hj, hj.symm])
  set pe := (u 0).ofLp ⬝ᵥ (w 1).ofLp with hpe
  set pf := (u 1).ofLp ⬝ᵥ (w 0).ofLp with hpf
  let s : ℂ := if pf = pe then -1 else 1
  have hs : starRingEnd ℂ s * s = 1 := by unfold s; split_ifs <;> simp
  have hsne : s * pf ≠ pe := by
    unfold s
    split_ifs with hfe
    · rw [hfe, neg_one_mul, ne_eq, neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero, not_or]
      exact ⟨two_ne_zero, hij⟩
    · rwa [one_mul]
  let sc : Fin 2 → ℂ := ![s, 1]
  have hsc : ∀ c, starRingEnd ℂ (sc c) * sc c = 1 := by
    intro c; fin_cases c
    · exact hs
    · simp [sc]
  let w' : Fin 2 → EuclideanSpace ℂ (Fin M) := fun c ↦ sc c • w c
  have hw' : Orthonormal ℂ w' := by
    rw [orthonormal_iff_ite] at hw ⊢
    intro a b
    simp only [w', inner_smul_left, inner_smul_right, hw a b]
    split_ifs with hab
    · subst hab; rw [mul_one, mul_comm]; exact hsc a
    · rw [mul_zero, mul_zero]
  -- preimages `C` and `A`
  choose pa ha using fun c ↦ LinearMap.mem_range.1 (bV (![i₀, i₁] c)).2
  choose pb hb using fun c ↦ LinearMap.mem_range.1 (bW (![j₁, j₀] c)).2
  have hX : HT * (Matrix.of fun j c ↦ pa c j) = Matrix.of fun i c ↦ u c i := by
    ext i c
    have := congrArg (fun v : EuclideanSpace ℂ (Fin M) ↦ v i) (ha c)
    simpa [toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct, u] using this
  have hentry : ∀ a b, ((Matrix.of fun i c ↦ u c i)ᵀ * Matrix.of fun i c ↦ w' c i) a b =
      sc b * ((u a).ofLp ⬝ᵥ (w b).ofLp) := by
    intro a b
    simp only [Matrix.mul_apply, transpose_apply, of_apply, w', PiLp.smul_apply, smul_eq_mul,
      dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨Matrix.of fun j c ↦ pa c j, Matrix.of fun i c ↦ w' c i,
    Matrix.of fun r c ↦ sc c * pb c r, ?_, ?_, ?_⟩
  · rw [hX, gram_eq_one_of_orthonormal u hu, gram_eq_one_of_orthonormal w' hw']
  · ext i c
    have := congrArg (fun v : EuclideanSpace ℂ (Fin M) ↦ v i) (hb c)
    simp only [toLpLin_apply, PiLp.toLp_apply] at this
    simp only [w', w, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply, ← this, mulVec,
      dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro hsym
    have h10 := hsym.apply 1 0
    rw [hX, hentry, hentry] at h10
    apply hsne
    simpa [sc, ← hpe, ← hpf] using h10.symm

/-- If `rank H_T ≥ 2`, `rank H_R ≥ 2` and `H_R H_T* ≠ 0`, then there is a unitary `Θ₀` such that no
reciprocal passive RIS `Θ` produces `H_R Θ H_T C = H_R Θ₀ H_T C`, for some `C`. In particular,
no reciprocal RIS produces `H_R Θ H_T = H_R Θ₀ H_T`. -/
theorem exists_unitary_forall_not_isSymm (HT : Matrix (Fin M) (Fin NT) ℂ)
    (HR : Matrix (Fin NR) (Fin M) ℂ) (hT : 2 ≤ HT.rank) (hR : 2 ≤ HR.rank)
    (h : HR * cj HT ≠ 0) :
    ∃ C : Matrix (Fin NT) (Fin 2) ℂ, ∃ Θ₀ ∈ unitaryGroup (Fin M) ℂ, ∀ Θ ∈ passiveSet (Fin M),
      HR * Θ * (HT * C) = HR * Θ₀ * (HT * C) → ¬ Θ.IsSymm := by
  obtain ⟨C, Y, A, hgram, hY, hns⟩ := exists_orthonormal_not_isSymm HT HR hT hR h
  obtain ⟨Θ₀, hΘ₀, hΘ₀X⟩ := (exists_unitary_mul_eq_iff _ _).2 hgram
  refine ⟨C, Θ₀, hΘ₀, fun Θ hΘ hΘX hs ↦ hns ?_⟩
  have := mul_eq_of_mul_eq HR hgram hY hΘ
    (by rw [← Matrix.mul_assoc, hΘX, Matrix.mul_assoc, hΘ₀X])
  rw [← this]
  simpa [Matrix.mul_assoc] using isSymm_transpose_mul_mul hs (HT * C)

/-! ### Conditions for every metric: Propositions 2 and 3 -/

/-- If `rank H_T ≥ 2`, `rank H_R ≥ 2` and `H_R H_T* ≠ 0`, then for the metric
`f(H_R Θ H_T) = -‖H_R Θ H_T - H_R Θ₀ H_T‖_F²` an optimal non-reciprocal RIS exists but no
reciprocal RIS is optimal. -/
theorem exists_metric_not_performs (h𝒜 : IsFeasible 𝒜 rel) (HR : Matrix (Fin NR) (Fin M) ℂ)
    (HT : Matrix (Fin M) (Fin NT) ℂ) (hT : 2 ≤ HT.rank) (hR : 2 ≤ HR.rank)
    (h : HR * cj HT ≠ 0) :
    ∃ f : Matrix (Fin NR) (Fin NT) ℂ → ℝ, (∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (HR * Θ * HT)) 𝒜 Θ) ∧
      ¬ ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (HR * Θ * HT)) 𝒜 Θ := by
  obtain ⟨C, Θ₀, hΘ₀, hns⟩ := exists_unitary_forall_not_isSymm HT HR hT hR h
  refine ⟨negSqDist (HR * Θ₀ * HT), ⟨Θ₀, h𝒜.unitary_subset hΘ₀, fun Θ _ ↦ ?_⟩, ?_⟩
  · change negSqDist _ _ ≤ negSqDist _ _
    rw [negSqDist_self]
    exact negSqDist_nonpos _ _
  · rintro ⟨Θ, hΘ, hΘs, hmax⟩
    have h0 : 0 ≤ negSqDist (HR * Θ₀ * HT) (HR * Θ * HT) := by
      simpa using hmax (h𝒜.unitary_subset hΘ₀)
    refine hns Θ (h𝒜.subset_passiveSet hΘ) ?_ hΘs
    rw [← Matrix.mul_assoc, eq_of_negSqDist_nonneg h0, Matrix.mul_assoc]

/-- **Proposition 2.** Assume `H_T ≠ 0`. Reciprocal RIS performs as non-reciprocal RIS for every
metric of the form `f(Θ H_T)` (for which an optimal non-reciprocal RIS exists) if and only if
`rank H_T = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocal_iff (h𝒜 : IsFeasible 𝒜 rel)
    (HT : Matrix (Fin M) (Fin NT) ℂ) (hHT : HT ≠ 0) :
    (∀ f : Matrix (Fin M) (Fin NT) ℂ → ℝ, (∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (Θ * HT)) 𝒜 Θ) →
      ReciprocalPerformsAsNonReciprocal 𝒜 f HT) ↔ HT.rank = 1 := by
  refine ⟨fun hall ↦ by_contra fun hne ↦ ?_, fun hrank f hopt ↦
    reciprocalPerformsAsNonReciprocal_of_rank_eq_one h𝒜 f HT hrank hopt⟩
  have hT := two_le_rank hHT hne
  have h1 : 2 ≤ (1 : Matrix (Fin M) (Fin M) ℂ).rank := by
    rw [rank_one, Fintype.card_fin]
    exact hT.trans (rank_le_height HT)
  obtain ⟨f, hopt, hnot⟩ := exists_metric_not_performs h𝒜 1 HT hT h1
    (by rw [Matrix.one_mul]; exact cj_ne_zero hHT)
  simp only [Matrix.one_mul] at hopt hnot
  exact hnot (hall f hopt)

/-- Analogue of **Proposition 2** for metrics of the form `f(H_R Θ)`: assume `H_R ≠ 0`; then
reciprocal RIS performs as non-reciprocal RIS for every such metric if and only if
`rank H_R = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocalRx_iff (h𝒜 : IsFeasible 𝒜 rel)
    (HR : Matrix (Fin NR) (Fin M) ℂ) (hHR : HR ≠ 0) :
    (∀ f : Matrix (Fin NR) (Fin M) ℂ → ℝ, (∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (HR * Θ)) 𝒜 Θ) →
      ReciprocalPerformsAsNonReciprocalRx 𝒜 f HR) ↔ HR.rank = 1 := by
  refine ⟨fun hall ↦ by_contra fun hne ↦ ?_, fun hrank f hopt ↦
    reciprocalPerformsAsNonReciprocalRx_of_rank_eq_one h𝒜 f HR hrank hopt⟩
  have hR := two_le_rank hHR hne
  have h1 : 2 ≤ (1 : Matrix (Fin M) (Fin M) ℂ).rank := by
    rw [rank_one, Fintype.card_fin]
    exact hR.trans (by simpa using rank_le_height HRᵀ)
  obtain ⟨f, hopt, hnot⟩ := exists_metric_not_performs h𝒜 HR 1 h1 hR
    (by rwa [cj_one, Matrix.mul_one])
  simp only [Matrix.mul_one] at hopt hnot
  exact hnot (hall f hopt)

/-- **Proposition 3.** Assume `H_R H_T* ≠ 0`. Reciprocal RIS performs as non-reciprocal RIS for
every metric of the form `f(H_R Θ H_T)` (for which an optimal non-reciprocal RIS exists) if and
only if `rank H_T = 1` or `rank H_R = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocal_channel_iff (h𝒜 : IsFeasible 𝒜 rel)
    (HR : Matrix (Fin NR) (Fin M) ℂ) (HT : Matrix (Fin M) (Fin NT) ℂ) (h : HR * cj HT ≠ 0) :
    (∀ f : Matrix (Fin NR) (Fin NT) ℂ → ℝ, (∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (HR * Θ * HT)) 𝒜 Θ) →
      ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (HR * Θ * HT)) 𝒜 Θ) ↔
      HT.rank = 1 ∨ HR.rank = 1 := by
  refine ⟨fun hall ↦ by_contra fun hne ↦ ?_, fun hrank f hopt ↦
    reciprocalPerformsAsNonReciprocal_channel_of_rank_eq_one h𝒜 f 0 HR HT hrank
      (by simpa using hopt) |>.imp fun _ ↦ by simp⟩
  simp only [not_or] at hne
  have hT0 : HT ≠ 0 := by rintro rfl; simp at h
  have hR0 : HR ≠ 0 := by rintro rfl; simp at h
  obtain ⟨f, hopt, hnot⟩ := exists_metric_not_performs h𝒜 HR HT (two_le_rank hT0 hne.1)
    (two_le_rank hR0 hne.2) h
  exact hnot (hall f hopt)

/-! ### Conditions for every metric with precoding: Propositions 5 and 6 -/

/-- The `2 × K` matrix `E = [I, 0]`, so that the precoder `F₀ = C E = [C, 0]` transmits on the
first two streams only, and `F₀ Eᵀ = C`. -/
def selectTwo (hK : 2 ≤ K) : Matrix (Fin 2) (Fin K) ℂ :=
  Matrix.of fun a j ↦ if j = Fin.castLE hK a then 1 else 0

lemma selectTwo_mul_transpose (hK : 2 ≤ K) : selectTwo hK * (selectTwo hK)ᵀ = 1 := by
  ext a b
  simp [selectTwo, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj, eq_comm]

/-- If `K ≥ 2`, `rank H_T ≥ 2`, `rank H_R ≥ 2` and `H_R H_T* ≠ 0`, then for the precoders
`𝓕 = ℂ^{N_T×K}` and the metric `g(F, H_R Θ H_T F) = -‖F - F₀‖_F² - ‖H_R Θ H_T F - H_R Θ₀ H_T F₀‖_F²`
an optimal pair exists but no optimal pair has a reciprocal RIS. -/
theorem exists_metric_not_performs_withPrecoding (h𝒜 : IsFeasible 𝒜 rel)
    (HR : Matrix (Fin NR) (Fin M) ℂ) (HT : Matrix (Fin M) (Fin NT) ℂ) (hK : 2 ≤ K)
    (hT : 2 ≤ HT.rank) (hR : 2 ≤ HR.rank) (h : HR * cj HT ≠ 0) :
    ∃ g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin NR) (Fin K) ℂ → ℝ,
      (∃ Θ ∈ 𝒜, ∃ F ∈ (Set.univ : Set (Matrix (Fin NT) (Fin K) ℂ)),
        IsMaxOn (fun p ↦ g p.2 (HR * p.1 * HT * p.2)) (𝒜 ×ˢ Set.univ) (Θ, F)) ∧
      ¬ ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ (Set.univ : Set (Matrix (Fin NT) (Fin K) ℂ)),
        IsMaxOn (fun p ↦ g p.2 (HR * p.1 * HT * p.2)) (𝒜 ×ˢ Set.univ) (Θ, F) := by
  obtain ⟨C, Θ₀, hΘ₀, hns⟩ := exists_unitary_forall_not_isSymm HT HR hT hR h
  set F₀ := C * selectTwo hK
  refine ⟨fun (F : Matrix (Fin NT) (Fin K) ℂ) (Z : Matrix (Fin NR) (Fin K) ℂ) ↦
    negSqDist F₀ F + negSqDist (HR * Θ₀ * HT * F₀) Z,
    ⟨Θ₀, h𝒜.unitary_subset hΘ₀, F₀, trivial, isMaxOn_iff.2 fun p _ ↦ ?_⟩, ?_⟩
  · simp only [negSqDist_self, add_zero]
    exact add_nonpos (negSqDist_nonpos _ _) (negSqDist_nonpos _ _)
  · rintro ⟨Θ, hΘ, hΘs, F, -, hmax⟩
    have h0 := isMaxOn_iff.1 hmax _ (Set.mk_mem_prod (h𝒜.unitary_subset hΘ₀) (Set.mem_univ F₀))
    simp only [negSqDist_self, add_zero] at h0
    have h1 := negSqDist_nonpos F₀ F
    have h2 := negSqDist_nonpos (HR * Θ₀ * HT * F₀) (HR * Θ * HT * F)
    have hF : F = F₀ := eq_of_negSqDist_nonneg (by linarith)
    have hZ := eq_of_negSqDist_nonneg (show 0 ≤ negSqDist (HR * Θ₀ * HT * F₀) (HR * Θ * HT * F)
      by linarith)
    subst hF
    refine hns Θ (h𝒜.subset_passiveSet hΘ) ?_ hΘs
    have := congrArg (· * (selectTwo hK)ᵀ) hZ
    simpa [F₀, Matrix.mul_assoc, selectTwo_mul_transpose] using this

/-- **Proposition 5.** Assume `H_T ≠ 0` and `K ≥ 1`. Reciprocal RIS performs as non-reciprocal
RIS in the presence of precoding for every metric of the form `g(F, Θ H_T F)` and every set of
precoders `𝓕 ⊆ ℂ^{N_T×K}` (for which an optimal pair exists) if and only if `K = 1` or
`rank H_T = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocalWithPrecoding_iff (h𝒜 : IsFeasible 𝒜 rel)
    (HT : Matrix (Fin M) (Fin NT) ℂ) (hHT : HT ≠ 0) (hK : K ≠ 0) :
    (∀ (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
      (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ),
      (∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (p.1 * HT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) →
        ReciprocalPerformsAsNonReciprocalWithPrecoding 𝒜 g HT 𝓕) ↔ K = 1 ∨ HT.rank = 1 := by
  constructor
  · intro hall
    by_contra hne
    simp only [not_or] at hne
    have hT := two_le_rank hHT hne.2
    have h1 : 2 ≤ (1 : Matrix (Fin M) (Fin M) ℂ).rank := by
      rw [rank_one, Fintype.card_fin]
      exact hT.trans (rank_le_height HT)
    obtain ⟨g, hopt, hnot⟩ := exists_metric_not_performs_withPrecoding (K := K) h𝒜 1 HT
      (by omega) hT h1 (by rw [Matrix.one_mul]; exact cj_ne_zero hHT)
    simp only [Matrix.one_mul] at hopt hnot
    exact hnot (hall _ g hopt)
  · intro hcond 𝓕 g hopt
    obtain ⟨Θ, hΘ, F, hF, hmax⟩ := hopt
    refine (reciprocalPerformsAsNonReciprocalWithPrecoding_iff h𝒜 g HT 𝓕).2
      ⟨Θ, hΘ, F, hF, hmax, ?_⟩
    rcases hcond with rfl | hrank
    · exact IsSymm.ext fun i j ↦ by rw [Subsingleton.elim i j]
    · simpa [Matrix.mul_assoc] using isSymm_transpose_mul_mul_of_rank_le_one (HT * F)
        ((rank_mul_le_left HT F).trans hrank.le) Θ

/-- **Proposition 6.** Assume `H_R H_T* ≠ 0` and `K ≥ 1`. Reciprocal RIS performs as
non-reciprocal RIS in the presence of precoding for every metric of the form
`g(F, H_R Θ H_T F)` and every set of precoders `𝓕 ⊆ ℂ^{N_T×K}` (for which an optimal pair
exists) if and only if `K = 1`, `rank H_T = 1`, or `rank H_R = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocalWithPrecoding_channel_iff
    (h𝒜 : IsFeasible 𝒜 rel) (HR : Matrix (Fin NR) (Fin M) ℂ) (HT : Matrix (Fin M) (Fin NT) ℂ)
    (h : HR * cj HT ≠ 0) (hK : K ≠ 0) :
    (∀ (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
      (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin NR) (Fin K) ℂ → ℝ),
      (∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (HR * p.1 * HT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) →
        ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ 𝓕,
          IsMaxOn (fun p ↦ g p.2 (HR * p.1 * HT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) ↔
      K = 1 ∨ HT.rank = 1 ∨ HR.rank = 1 := by
  constructor
  · intro hall
    by_contra hne
    simp only [not_or] at hne
    have hT0 : HT ≠ 0 := by rintro rfl; simp at h
    have hR0 : HR ≠ 0 := by rintro rfl; simp at h
    obtain ⟨g, hopt, hnot⟩ := exists_metric_not_performs_withPrecoding (K := K) h𝒜 HR HT
      (by omega) (two_le_rank hT0 hne.2.1) (two_le_rank hR0 hne.2.2) h
    exact hnot (hall _ g hopt)
  · intro hcond 𝓕 g hopt
    obtain ⟨Θ, hΘ, F, hF, hmax⟩ := hopt
    rcases hcond with hK1 | hrank | hrank
    · refine (exists_symm_isMaxOn_prod_iff h𝒜.reproduces HT 𝓕 id _ fun _ _ _ h ↦ ?_).2
        ⟨Θ, hΘ, F, hF, hmax, ?_⟩
      · simp only [id] at h; simp only [Matrix.mul_assoc] at h ⊢; rw [h]
      · subst hK1; exact IsSymm.ext fun i j ↦ by rw [Subsingleton.elim i j]
    · refine (exists_symm_isMaxOn_prod_iff h𝒜.reproduces HT 𝓕 id _ fun _ _ _ h ↦ ?_).2
        ⟨Θ, hΘ, F, hF, hmax, ?_⟩
      · simp only [id] at h; simp only [Matrix.mul_assoc] at h ⊢; rw [h]
      · simpa [Matrix.mul_assoc] using isSymm_transpose_mul_mul_of_rank_le_one (HT * F)
          ((rank_mul_le_left HT F).trans hrank.le) Θ
    · refine (exists_symm_isMaxOn_prod_iff h𝒜.reproduces_transpose HRᵀ 𝓕
        (fun _ ↦ (1 : Matrix (Fin NR) (Fin NR) ℂ)) _ fun _ _ _ h ↦ ?_).2
          ⟨Θ, hΘ, F, hF, hmax, ?_⟩
      · simp only [Matrix.mul_one] at h; simp only [mul_eq_of_transpose h]
      · simpa using isSymm_transpose_mul_mul_of_rank_le_one HRᵀ
          (by rw [rank_transpose, hrank]) Θᵀ

end EveryMetric

/-! ## Section VI: extension to RIS with mutual coupling -/

section MutualCoupling

variable {M NT NR K : ℕ}
variable {𝒜 : Set (Matrix (Fin M) (Fin M) ℂ)} {rel : ∀ K : ℕ, Matrix (Fin K) (Fin K) ℂ → Prop}

/-! ### System model with mutual coupling -/

/-- `Φ(Θ) = (I - Θ S_II)⁻¹ Θ`, through which the RIS acts in the presence of mutual coupling, so
that the channel is `H = S_RT + S_RI Φ(Θ) S_IT` (eqs. (51) and (52)). -/
noncomputable def Φ (SII Θ : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (1 - Θ * SII)⁻¹ * Θ

/-- Without mutual coupling, `S_II = 0` and `Φ(Θ) = Θ`. -/
@[simp] lemma Φ_zero (Θ : Matrix (Fin M) (Fin M) ℂ) : Φ 0 Θ = Θ := by simp [Φ]

/-- `xᴴ (I - Aᴴ A) x = ‖x‖² - ‖A x‖²`. -/
lemma dotProduct_one_sub_mulVec (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    star x ⬝ᵥ ((1 - Aᴴ * A) *ᵥ x) = star x ⬝ᵥ x - star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

open scoped Matrix.Norms.L2Operator in
/-- `‖S_II‖ < 1` (spectral norm) implies that `I - S_IIᴴ S_II` is positive definite. -/
lemma posDef_one_sub_of_norm_lt_one {S : Matrix (Fin M) (Fin M) ℂ} (hS : ‖S‖ < 1) :
    (1 - Sᴴ * S).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩
  · simp [IsHermitian, conjTranspose_sub, conjTranspose_mul]
  rw [dotProduct_one_sub_mulVec]
  have hnorm : ∀ y : Fin M → ℂ, star y ⬝ᵥ y = ((‖WithLp.toLp 2 y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 y)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    simpa using this
  have hlt : ‖WithLp.toLp 2 (S *ᵥ x)‖ < ‖WithLp.toLp 2 x‖ := by
    have hx' : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.2 (by simpa using hx)
    calc ‖WithLp.toLp 2 (S *ᵥ x)‖ ≤ ‖S‖ * ‖WithLp.toLp 2 x‖ := l2_opNorm_mulVec S _
      _ < 1 * ‖WithLp.toLp 2 x‖ := by gcongr
      _ = ‖WithLp.toLp 2 x‖ := one_mul _
  rw [hnorm, hnorm, ← Complex.ofReal_sub, Complex.zero_lt_real, sub_pos]
  exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero

/-- If `I - S_IIᴴ S_II` is positive definite, then `I - Θ S_II` is invertible for every passive `Θ`.
-/
lemma isUnit_one_sub_mul {SII : Matrix (Fin M) (Fin M) ℂ} (hS : (1 - SIIᴴ * SII).PosDef)
    {Θ : Matrix (Fin M) (Fin M) ℂ} (hΘ : Θ ∈ passiveSet (Fin M)) : IsUnit (1 - Θ * SII) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hv' : Θ *ᵥ (SII *ᵥ v) = v := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, ← mulVec_mulVec] at hv0
    exact hv0.symm
  have h1 := hS.dotProduct_mulVec_pos hv
  have h2 := (le_iff.1 hΘ).dotProduct_mulVec_nonneg (SII *ᵥ v)
  rw [dotProduct_one_sub_mulVec] at h1 h2
  rw [hv'] at h2
  have := add_pos_of_pos_of_nonneg h1 h2
  simp at this

variable {SII : Matrix (Fin M) (Fin M) ℂ}

/-- **Step 1 of the proof of Lemma 4.** For passive `Θ`, `Φ(Θ) X = Y` if and only if
`Θ (X + S_II Y) = Y`, which is linear in `Θ`. -/
lemma Φ_mul_eq_iff (hS : (1 - SIIᴴ * SII).PosDef) {Θ : Matrix (Fin M) (Fin M) ℂ}
    (hΘ : Θ ∈ passiveSet (Fin M)) {K : ℕ} (X Y : Matrix (Fin M) (Fin K) ℂ) :
    Φ SII Θ * X = Y ↔ Θ * (X + SII * Y) = Y := by
  have hU := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_mul hS hΘ)
  constructor
  · rintro rfl
    have : (1 - Θ * SII) * (Φ SII Θ * X) = Θ * X := by
      rw [Φ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.one_mul]
    rw [Matrix.mul_add, ← Matrix.mul_assoc Θ, ← this]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  · intro h
    have : (1 - Θ * SII) * Y = Θ * X := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      nth_rewrite 1 [← h]
      rw [Matrix.mul_add]
      abel
    rw [Φ, Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, nonsing_inv_mul _ hU, Matrix.one_mul]

/-- `(A + B)` is symmetric if `B` is, if and only if `A` is. -/
lemma isSymm_add_iff {n : Type} {A B : Matrix n n ℂ} (hB : B.IsSymm) :
    (A + B).IsSymm ↔ A.IsSymm := by
  simp only [IsSymm, transpose_add, hB.eq, add_left_inj]

/-- With `S_II` symmetric, `(X + S_II Y)ᵀ Y` is symmetric if and only if `Xᵀ Y` is. -/
lemma isSymm_add_mul_transpose_mul_iff (hSs : SII.IsSymm) {K : ℕ}
    (X Y : Matrix (Fin M) (Fin K) ℂ) : ((X + SII * Y)ᵀ * Y).IsSymm ↔ (Xᵀ * Y).IsSymm := by
  rw [transpose_add, Matrix.add_mul, transpose_mul, hSs.eq, isSymm_add_iff]
  simpa [Matrix.mul_assoc] using isSymm_transpose_mul_mul hSs Y

/-- In the presence of mutual coupling, a feasible RIS reproduces `Φ(Θ) X` with a reciprocal RIS
whenever `Xᵀ Φ(Θ) X` is symmetric, and `Φ(Θ)` is symmetric when `Θ` is. -/
theorem IsFeasible.reproduces_Φ (h𝒜 : IsFeasible 𝒜 rel) (hSs : SII.IsSymm)
    (hS : (1 - SIIᴴ * SII).PosDef) : Reproduces 𝒜 (Φ SII) := by
  refine ⟨fun Θ hΘ hΘs ↦ ?_, fun Θ hΘ K X hX ↦ ?_⟩
  · -- `Θ (I + S_II Φ) = Φ`, so `(I + S_II Φ)ᵀ Φ` and hence `Φ` are symmetric
    have h := (Φ_mul_eq_iff hS (h𝒜.subset_passiveSet hΘ) (1 : Matrix (Fin M) (Fin M) ℂ)
      (Φ SII Θ * 1)).1 rfl
    have := isSymm_transpose_mul_mul hΘs (1 + SII * (Φ SII Θ * 1))
    rw [Matrix.mul_assoc, h, isSymm_add_mul_transpose_mul_iff hSs] at this
    simpa using this
  · have hP := h𝒜.subset_passiveSet hΘ
    have h := (Φ_mul_eq_iff hS hP X (Φ SII Θ * X)).1 rfl
    obtain ⟨Θs, hΘs, hΘss, hX'⟩ := h𝒜.reproduces.2 Θ hΘ (X + SII * (Φ SII Θ * X)) (by
      rw [id, Matrix.mul_assoc, h, isSymm_add_mul_transpose_mul_iff hSs]
      simpa [Matrix.mul_assoc] using hX)
    refine ⟨Θs, hΘs, hΘss, (Φ_mul_eq_iff hS (h𝒜.subset_passiveSet hΘs) _ _).2 ?_⟩
    simpa [h] using hX'

/-! ### Definition 4 and Proposition 8 -/

/-- **Definition 4** (with `𝒜 = 𝒰`, and its passive version with `𝒜 = Ū`). Reciprocal RIS performs
as non-reciprocal RIS in the presence of mutual coupling when some symmetric `Θ⋆ ∈ 𝒜` maximizes
`f(Φ(Θ) S_IT)` over `𝒜`. -/
def ReciprocalPerformsAsNonReciprocalMC (𝒜 : Set (Matrix (Fin M) (Fin M) ℂ))
    (f : Matrix (Fin M) (Fin NT) ℂ → ℝ) (SII : Matrix (Fin M) (Fin M) ℂ)
    (SIT : Matrix (Fin M) (Fin NT) ℂ) : Prop :=
  ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (Φ SII Θ * SIT)) 𝒜 Θ

/-- **Proposition 8.** Assume `S_II` symmetric and `I - S_IIᴴ S_II` positive definite (e.g.
`‖S_II‖ < 1`, see `posDef_one_sub_of_norm_lt_one`). Reciprocal RIS performs as non-reciprocal RIS
in the presence of mutual coupling if and only if there exists an optimal non-reciprocal RIS `Θ⋆`
for which the round-trip channel `S_ITᵀ Φ(Θ⋆) S_IT` is symmetric. -/
theorem reciprocalPerformsAsNonReciprocalMC_iff (h𝒜 : IsFeasible 𝒜 rel) (hSs : SII.IsSymm)
    (hS : (1 - SIIᴴ * SII).PosDef) (f : Matrix (Fin M) (Fin NT) ℂ → ℝ)
    (SIT : Matrix (Fin M) (Fin NT) ℂ) :
    ReciprocalPerformsAsNonReciprocalMC 𝒜 f SII SIT ↔
      ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (Φ SII Θ * SIT)) 𝒜 Θ ∧ (SITᵀ * Φ SII Θ * SIT).IsSymm :=
  exists_symm_isMaxOn_iff (h𝒜.reproduces_Φ hSs hS) SIT _ fun _ _ h ↦ by rw [h]

end MutualCoupling

section Lemma4

variable {M NT NR K : ℕ}
variable {𝒜 : Set (Matrix (Fin M) (Fin M) ℂ)} {rel : ∀ K : ℕ, Matrix (Fin K) (Fin K) ℂ → Prop}
variable {SII : Matrix (Fin M) (Fin M) ℂ}

/-! ### Lemma 4: equivalent system without mutual coupling -/

/-- A Hermitian square root `L` of `(I - S_IIᴴ S_II)⁻¹` exists (e.g. the positive definite one). -/
lemma exists_isHermitian_mul_self_eq_inv (hS : (1 - SIIᴴ * SII).PosDef) :
    ∃ L : Matrix (Fin M) (Fin M) ℂ, L.IsHermitian ∧ L * L = (1 - SIIᴴ * SII)⁻¹ := by
  obtain ⟨L, hL, h⟩ :=
    CStarAlgebra.nonneg_iff_exists_isSelfAdjoint_and_eq_mul_self.mp hS.inv.posSemidef.nonneg
  exact ⟨L, hL, h.symm⟩

/-- The algebraic facts about `L` used in the proof of Lemma 4: `L` is invertible, and
eqs. (57) and (58). -/
lemma facts_L (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef) {L : Matrix (Fin M) (Fin M) ℂ}
    (hL : L.IsHermitian) (hLL : L * L = (1 - SIIᴴ * SII)⁻¹) :
    IsUnit L.det ∧ L⁻¹ᴴ = L⁻¹ ∧ L⁻¹ * L⁻¹ = 1 - SIIᴴ * SII ∧
      Lᵀᴴ * Lᵀ = 1 + SII * (L * L) * SIIᴴ ∧ (L * L * SIIᴴ).IsSymm := by
  set P := 1 - SIIᴴ * SII with hPdef
  have hP : IsUnit P.det := (isUnit_iff_isUnit_det _).1 hS.isUnit
  have hLu : IsUnit L.det := by
    have : IsUnit (L * L).det := by rw [hLL]; exact (isUnit_iff_isUnit_det _).1 hS.inv.isUnit
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have hPi : P⁻¹ - SIIᴴ * SII * P⁻¹ = 1 := by
    rw [← mul_nonsing_inv P hP, hPdef, Matrix.sub_mul, Matrix.one_mul]
  have hSc : SIIᴴᵀ = SIIᴴ := by rw [transpose_conjTranspose_eq_cj, ← cj_transpose, hSs.eq]
  -- eq. (57): `(Lᵀ)² = (I - S_II S_IIᴴ)⁻¹ = I + S_II L² S_IIᴴ`
  have h57 : P⁻¹ᵀ = 1 + SII * P⁻¹ * SIIᴴ := by
    rw [transpose_nonsing_inv]
    refine inv_eq_right_inv ?_
    have hPt : Pᵀ = 1 - SII * SIIᴴ := by
      rw [hPdef, transpose_sub, transpose_one, transpose_mul, hSc, hSs.eq]
    calc Pᵀ * (1 + SII * P⁻¹ * SIIᴴ)
        = 1 - SII * SIIᴴ + SII * (P⁻¹ - SIIᴴ * SII * P⁻¹) * SIIᴴ := by rw [hPt]; noncomm_ring
      _ = 1 := by rw [hPi]; noncomm_ring
  refine ⟨hLu, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_nonsing_inv, hL.eq]
  · rw [← Matrix.mul_inv_rev, hLL, nonsing_inv_nonsing_inv _ hP]
  · rw [hL.transpose.eq, ← transpose_mul, hLL, h57]
  · -- eq. (58)
    rw [hLL, IsSymm, transpose_mul, hSc, h57]
    calc SIIᴴ * (1 + SII * P⁻¹ * SIIᴴ) = (1 + SIIᴴ * SII * P⁻¹) * SIIᴴ := by noncomm_ring
      _ = P⁻¹ * SIIᴴ := by rw [← hPi]; noncomm_ring

/-- **Lemma 4** (lossless with `𝒜 = 𝒰`, and passive with `𝒜 = Ū`). Assume `S_II` symmetric and
`I - S_IIᴴ S_II` positive definite, and let `L` be a Hermitian square root of
`(I - S_IIᴴ S_II)⁻¹` and `H̃_T = Lᵀ S_IT`. The matrices `Φ(Θ) S_IT` that can be produced by
non-reciprocal and reciprocal RISs are those of the form `L² S_IIᴴ S_IT + L Θ̃ H̃_T` with `Θ̃`
non-reciprocal and reciprocal, respectively (eqs. (55) and (56)). -/
theorem image_Φ_mul_eq (h𝒜 : IsFeasible 𝒜 rel) (hSs : SII.IsSymm)
    (hS : (1 - SIIᴴ * SII).PosDef) {L : Matrix (Fin M) (Fin M) ℂ} (hL : L.IsHermitian)
    (hLL : L * L = (1 - SIIᴴ * SII)⁻¹) (SIT : Matrix (Fin M) (Fin NT) ℂ) :
    (fun Θ ↦ Φ SII Θ * SIT) '' 𝒜 =
        (fun Θ ↦ L * L * SIIᴴ * SIT + L * Θ * (Lᵀ * SIT)) '' 𝒜 ∧
      (fun Θ ↦ Φ SII Θ * SIT) '' {Θ ∈ 𝒜 | Θ.IsSymm} =
        (fun Θ ↦ L * L * SIIᴴ * SIT + L * Θ * (Lᵀ * SIT)) '' {Θ ∈ 𝒜 | Θ.IsSymm} := by
  obtain ⟨hLu, hQh, hQQ, hLtLt, h58⟩ := facts_L hSs hS hL hLL
  have hQL : L⁻¹ * L = 1 := nonsing_inv_mul L hLu
  have hLQ : L * L⁻¹ = 1 := mul_nonsing_inv L hLu
  set H := Lᵀ * SIT with hH
  -- for a given `Y`, the matrices `X` of Step 1 and `Z` of Step 2
  have hYZ : ∀ (Y : Matrix (Fin M) (Fin NT) ℂ) (Θ : Matrix (Fin M) (Fin M) ℂ),
      L * L * SIIᴴ * SIT + L * Θ * H = Y ↔ Θ * H = L⁻¹ * Y - L * SIIᴴ * SIT := by
    intro Y Θ
    constructor
    · rintro rfl
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, hQL, Matrix.one_mul]
      abel
    · intro h
      rw [Matrix.mul_assoc L Θ, h, Matrix.mul_sub, ← Matrix.mul_assoc, hLQ, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      abel
  -- eq. (59)
  have h59 : ∀ Y : Matrix (Fin M) (Fin NT) ℂ, (SIT + SII * Y)ᴴ * (SIT + SII * Y) - Yᴴ * Y =
      Hᴴ * H - (L⁻¹ * Y - L * SIIᴴ * SIT)ᴴ * (L⁻¹ * Y - L * SIIᴴ * SIT) := by
    intro Y
    have hQQ' : ∀ B : Matrix (Fin M) (Fin NT) ℂ, L⁻¹ * (L⁻¹ * B) = B - SIIᴴ * (SII * B) := by
      intro B; rw [← Matrix.mul_assoc, hQQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hQL' : ∀ B : Matrix (Fin M) (Fin NT) ℂ, L⁻¹ * (L * B) = B := by
      intro B; rw [← Matrix.mul_assoc, hQL, Matrix.one_mul]
    have hLQ' : ∀ B : Matrix (Fin M) (Fin NT) ℂ, L * (L⁻¹ * B) = B := by
      intro B; rw [← Matrix.mul_assoc, hLQ, Matrix.one_mul]
    have hLL' : ∀ B : Matrix (Fin M) (Fin NT) ℂ, L * (L * B) = (1 - SIIᴴ * SII)⁻¹ * B := by
      intro B; rw [← Matrix.mul_assoc, hLL]
    have hLt' : ∀ B : Matrix (Fin M) (Fin NT) ℂ, Lᵀᴴ * (Lᵀ * B) =
        B + SII * ((1 - SIIᴴ * SII)⁻¹ * (SIIᴴ * B)) := by
      intro B; rw [← Matrix.mul_assoc, hLtLt, hLL]; simp only [Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_assoc]
    simp only [hH, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, hQh, hL.eq,
      conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, hQQ', hQL', hLQ', hLL', hLt']
    abel
  -- eq. (60): `S_ITᵀ Y = S_ITᵀ L² S_IIᴴ S_IT + H̃_Tᵀ Z`
  have h60 : ∀ Y : Matrix (Fin M) (Fin NT) ℂ, (SITᵀ * Y).IsSymm ↔
      (Hᵀ * (L⁻¹ * Y - L * SIIᴴ * SIT)).IsSymm := by
    intro Y
    have : SITᵀ * Y = Hᵀ * (L⁻¹ * Y - L * SIIᴴ * SIT) + SITᵀ * (L * L * SIIᴴ) * SIT := by
      rw [hH, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.mul_assoc SITᵀ L,
        ← Matrix.mul_assoc L, hLQ, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [this, isSymm_add_iff (isSymm_transpose_mul_mul h58 SIT)]
  -- membership in the two sides
  have hleft : ∀ (s : Set (Matrix (Fin M) (Fin M) ℂ)) (Y : Matrix (Fin M) (Fin NT) ℂ), s ⊆ 𝒜 →
      (Y ∈ (fun Θ ↦ Φ SII Θ * SIT) '' s ↔ ∃ Θ ∈ s, Θ * (SIT + SII * Y) = Y) := by
    intro s Y hs
    exact exists_congr fun Θ ↦ and_congr_right fun hΘ ↦
      Φ_mul_eq_iff hS (h𝒜.subset_passiveSet (hs hΘ)) SIT Y
  have hright : ∀ (s : Set (Matrix (Fin M) (Fin M) ℂ)) (Y : Matrix (Fin M) (Fin NT) ℂ),
      (Y ∈ (fun Θ ↦ L * L * SIIᴴ * SIT + L * Θ * (Lᵀ * SIT)) '' s ↔
        ∃ Θ ∈ s, Θ * H = L⁻¹ * Y - L * SIIᴴ * SIT) := by
    intro s Y
    exact exists_congr fun Θ ↦ and_congr_right fun _ ↦ hYZ Y Θ
  constructor
  · ext Y
    rw [hleft 𝒜 Y subset_rfl, hright, h𝒜.exists_mul_eq_iff, h𝒜.exists_mul_eq_iff, h59]
  · ext Y
    have hsep : {Θ ∈ 𝒜 | Θ.IsSymm} ⊆ 𝒜 := fun _ h ↦ h.1
    rw [hleft _ Y hsep, hright]
    simp only [Set.mem_sep_iff, and_assoc]
    rw [h𝒜.exists_symm_mul_eq_iff, h𝒜.exists_symm_mul_eq_iff, h59,
      isSymm_add_mul_transpose_mul_iff hSs, h60]

end Lemma4

section Proposition9

variable {M NT NR K : ℕ}
variable {𝒜 : Set (Matrix (Fin M) (Fin M) ℂ)} {rel : ∀ K : ℕ, Matrix (Fin K) (Fin K) ℂ → Prop}
variable {SII : Matrix (Fin M) (Fin M) ℂ}

/-! ### Proposition 9 -/

lemma exists_isMaxOn_of_image_eq {α β γ : Type*} {A B : Set α} {A' B' : Set β}
    {φ : α → γ} {ψ : β → γ} (hA : φ '' A = ψ '' A') (hB : φ '' B = ψ '' B') (f : γ → ℝ)
    (h : ∃ x ∈ B, IsMaxOn (fun x ↦ f (φ x)) A x) : ∃ y ∈ B', IsMaxOn (fun y ↦ f (ψ y)) A' y := by
  obtain ⟨x, hx, hmax⟩ := h
  obtain ⟨y, hy, hxy⟩ : φ x ∈ ψ '' B' := hB ▸ Set.mem_image_of_mem φ hx
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  obtain ⟨x', hx', hxy'⟩ : ψ y' ∈ φ '' A := hA ▸ Set.mem_image_of_mem ψ hy'
  change f (ψ y') ≤ f (ψ y)
  rw [← hxy', hxy]
  exact hmax hx'

/-- If two parametrizations `φ` and `ψ` produce the same sets `φ(A) = ψ(A')` and
`φ(B) = ψ(B')`, then for any metric `f` some `x ∈ B` maximizes `f(φ(x))` over `A` if and only if
some `y ∈ B'` maximizes `f(ψ(y))` over `A'`. -/
lemma exists_isMaxOn_iff_of_image_eq {α β γ : Type*} {A B : Set α} {A' B' : Set β}
    {φ : α → γ} {ψ : β → γ} (hA : φ '' A = ψ '' A') (hB : φ '' B = ψ '' B') (f : γ → ℝ) :
    (∃ x ∈ B, IsMaxOn (fun x ↦ f (φ x)) A x) ↔ ∃ y ∈ B', IsMaxOn (fun y ↦ f (ψ y)) A' y :=
  ⟨exists_isMaxOn_of_image_eq hA hB f, exists_isMaxOn_of_image_eq hA.symm hB.symm f⟩

lemma exists_isMaxOn_prod_of_image_eq {α β γ δ : Type*} {A B : Set α} {A' B' : Set β}
    {φ : α → γ} {ψ : β → γ} (hA : φ '' A = ψ '' A') (hB : φ '' B = ψ '' B') (𝓕 : Set δ)
    (G : δ → γ → ℝ) (h : ∃ x ∈ B, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ G p.2 (φ p.1)) (A ×ˢ 𝓕) (x, F)) :
    ∃ y ∈ B', ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ G p.2 (ψ p.1)) (A' ×ˢ 𝓕) (y, F) := by
  obtain ⟨x, hx, F, hF, hmax⟩ := h
  obtain ⟨y, hy, hxy⟩ : φ x ∈ ψ '' B' := hB ▸ Set.mem_image_of_mem φ hx
  refine ⟨y, hy, F, hF, fun p hp ↦ ?_⟩
  obtain ⟨x', hx', hxy'⟩ : ψ p.1 ∈ φ '' A := hA ▸ Set.mem_image_of_mem ψ hp.1
  change G p.2 (ψ p.1) ≤ G F (ψ y)
  rw [← hxy', hxy]
  exact hmax (Set.mk_mem_prod hx' hp.2)

/-- The version of `exists_isMaxOn_iff_of_image_eq` for a joint optimization with a precoder. -/
lemma exists_isMaxOn_prod_iff_of_image_eq {α β γ δ : Type*} {A B : Set α} {A' B' : Set β}
    {φ : α → γ} {ψ : β → γ} (hA : φ '' A = ψ '' A') (hB : φ '' B = ψ '' B') (𝓕 : Set δ)
    (G : δ → γ → ℝ) :
    (∃ x ∈ B, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ G p.2 (φ p.1)) (A ×ˢ 𝓕) (x, F)) ↔
      ∃ y ∈ B', ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ G p.2 (ψ p.1)) (A' ×ˢ 𝓕) (y, F) :=
  ⟨exists_isMaxOn_prod_of_image_eq hA hB 𝓕 G,
    exists_isMaxOn_prod_of_image_eq hA.symm hB.symm 𝓕 G⟩

/-- `Θ ∈ {Θ ∈ 𝒜 | Θ.IsSymm}` written out. -/
lemma exists_mem_sep_iff {α : Type*} (s : Set α) (p q : α → Prop) :
    (∃ x ∈ {x ∈ s | p x}, q x) ↔ ∃ x ∈ s, p x ∧ q x := by
  simp only [Set.mem_sep_iff, and_assoc]

/-- The setting of Section VI: the equivalent system of Lemma 4, with `L` and `H̃_T = Lᵀ S_IT`. -/
structure EquivalentSystem (𝒜 : Set (Matrix (Fin M) (Fin M) ℂ)) (SII : Matrix (Fin M) (Fin M) ℂ)
    (SIT : Matrix (Fin M) (Fin NT) ℂ) (L : Matrix (Fin M) (Fin M) ℂ) : Prop where
  isUnit_det : IsUnit L.det
  cj_transpose : cj Lᵀ = L
  mul_self : L * L = (1 - SIIᴴ * SII)⁻¹
  image_eq : (fun Θ ↦ Φ SII Θ * SIT) '' 𝒜 =
    (fun Θ ↦ L * L * SIIᴴ * SIT + L * Θ * (Lᵀ * SIT)) '' 𝒜
  image_sep_eq : (fun Θ ↦ Φ SII Θ * SIT) '' {Θ ∈ 𝒜 | Θ.IsSymm} =
    (fun Θ ↦ L * L * SIIᴴ * SIT + L * Θ * (Lᵀ * SIT)) '' {Θ ∈ 𝒜 | Θ.IsSymm}

lemma exists_equivalentSystem (h𝒜 : IsFeasible 𝒜 rel) (hSs : SII.IsSymm)
    (hS : (1 - SIIᴴ * SII).PosDef) (SIT : Matrix (Fin M) (Fin NT) ℂ) :
    ∃ L, EquivalentSystem 𝒜 SII SIT L := by
  obtain ⟨L, hL, hLL⟩ := exists_isHermitian_mul_self_eq_inv hS
  obtain ⟨hA, hB⟩ := image_Φ_mul_eq h𝒜 hSs hS hL hLL SIT
  exact ⟨L, (facts_L hSs hS hL hLL).1, by rw [cj_transpose, hL.eq], hLL, hA, hB⟩

/-- **Proposition 9(a).** Assume `S_II` symmetric, `I - S_IIᴴ S_II` positive definite, and
`S_IT ≠ 0`. Reciprocal RIS performs as non-reciprocal RIS in the presence of mutual coupling for
every metric of the form `f(Φ(Θ) S_IT)` (for which an optimal non-reciprocal RIS exists) if and
only if `rank S_IT = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocalMC_iff (h𝒜 : IsFeasible 𝒜 rel)
    (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef) (SIT : Matrix (Fin M) (Fin NT) ℂ)
    (hSIT : SIT ≠ 0) :
    (∀ f : Matrix (Fin M) (Fin NT) ℂ → ℝ, (∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (Φ SII Θ * SIT)) 𝒜 Θ) →
      ReciprocalPerformsAsNonReciprocalMC 𝒜 f SII SIT) ↔ SIT.rank = 1 := by
  obtain ⟨L, hE⟩ := exists_equivalentSystem h𝒜 hSs hS SIT
  have hLt : IsUnit Lᵀ.det := by rw [det_transpose]; exact hE.isUnit_det
  have hrank : (Lᵀ * SIT).rank = SIT.rank := rank_mul_eq_right_of_isUnit_det _ _ hLt
  have hH : Lᵀ * SIT ≠ 0 := fun h ↦ hSIT (by
    rw [← Matrix.one_mul SIT, ← nonsing_inv_mul _ hLt, Matrix.mul_assoc, h, Matrix.mul_zero])
  -- the metric `f(Φ(Θ) S_IT)` is the metric `f(c + L Θ̃ H̃_T)` of the equivalent system
  have key : ∀ f : Matrix (Fin M) (Fin NT) ℂ → ℝ,
      ((∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (Φ SII Θ * SIT)) 𝒜 Θ) ↔
        ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (L * (L * (SIIᴴ * SIT)) + L * (Θ * (Lᵀ * SIT)))) 𝒜 Θ) ∧
      ((∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (Φ SII Θ * SIT)) 𝒜 Θ) ↔
        ∃ Θ ∈ 𝒜, Θ.IsSymm ∧
          IsMaxOn (fun Θ ↦ f (L * (L * (SIIᴴ * SIT)) + L * (Θ * (Lᵀ * SIT)))) 𝒜 Θ) := by
    intro f
    constructor
    · simpa [Matrix.mul_assoc] using exists_isMaxOn_iff_of_image_eq hE.image_eq hE.image_eq f
    · have := exists_isMaxOn_iff_of_image_eq hE.image_eq hE.image_sep_eq f
      rw [exists_mem_sep_iff, exists_mem_sep_iff] at this
      simpa [Matrix.mul_assoc] using this
  rw [← hrank, ← forall_reciprocalPerformsAsNonReciprocal_iff h𝒜 (Lᵀ * SIT) hH]
  constructor
  · intro hall g hopt
    -- `g` is the metric of the equivalent system corresponding to `f(Y) = g(L⁻¹ (Y - c))`
    have hg : ∀ Z, g (L⁻¹ * (L * (L * (SIIᴴ * SIT)) + L * Z - L * (L * (SIIᴴ * SIT)))) = g Z :=
      fun Z ↦ by
        rw [add_sub_cancel_left, ← Matrix.mul_assoc, nonsing_inv_mul _ hE.isUnit_det,
          Matrix.one_mul]
    have h1 := (key fun Y ↦ g (L⁻¹ * (Y - L * (L * (SIIᴴ * SIT))))).1.2
      (by simpa only [hg] using hopt)
    have h2 := (key fun Y ↦ g (L⁻¹ * (Y - L * (L * (SIIᴴ * SIT))))).2.1
      (hall (fun Y ↦ g (L⁻¹ * (Y - L * (L * (SIIᴴ * SIT))))) h1)
    simp only [hg] at h2
    exact h2
  · intro hall f hopt
    exact (key f).2.2 (hall (fun Z ↦ f (L * (L * (SIIᴴ * SIT)) + L * Z)) ((key f).1.1 hopt))

/-- **Proposition 9(b).** Assume `S_II` symmetric, `I - S_IIᴴ S_II` positive definite, and
`S_RI (I - S_IIᴴ S_II)⁻¹ S_IT* ≠ 0`. Reciprocal RIS performs as non-reciprocal RIS in the
presence of mutual coupling for every metric of the form `f(S_RI Φ(Θ) S_IT)` (for which an
optimal non-reciprocal RIS exists) if and only if `rank S_IT = 1` or `rank S_RI = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocalMC_channel_iff (h𝒜 : IsFeasible 𝒜 rel)
    (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef) (SRI : Matrix (Fin NR) (Fin M) ℂ)
    (SIT : Matrix (Fin M) (Fin NT) ℂ) (h : SRI * (1 - SIIᴴ * SII)⁻¹ * cj SIT ≠ 0) :
    (∀ f : Matrix (Fin NR) (Fin NT) ℂ → ℝ,
      (∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (SRI * Φ SII Θ * SIT)) 𝒜 Θ) →
        ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (SRI * Φ SII Θ * SIT)) 𝒜 Θ) ↔
      SIT.rank = 1 ∨ SRI.rank = 1 := by
  obtain ⟨L, hE⟩ := exists_equivalentSystem h𝒜 hSs hS SIT
  have hLt : IsUnit Lᵀ.det := by rw [det_transpose]; exact hE.isUnit_det
  have hrankT : (Lᵀ * SIT).rank = SIT.rank := rank_mul_eq_right_of_isUnit_det _ _ hLt
  have hrankR : (SRI * L).rank = SRI.rank := rank_mul_eq_left_of_isUnit_det _ _ hE.isUnit_det
  have hH : SRI * L * cj (Lᵀ * SIT) ≠ 0 := by
    rwa [cj_mul, hE.cj_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc SRI, hE.mul_self]
  -- the metric `f(S_RI Φ(Θ) S_IT)` is the metric `f(d + H̃_R Θ̃ H̃_T)` of the equivalent system
  have key : ∀ f : Matrix (Fin NR) (Fin NT) ℂ → ℝ,
      ((∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (SRI * Φ SII Θ * SIT)) 𝒜 Θ) ↔
        ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦
          f (SRI * (L * (L * (SIIᴴ * SIT))) + SRI * (L * (Θ * (Lᵀ * SIT))))) 𝒜 Θ) ∧
      ((∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (SRI * Φ SII Θ * SIT)) 𝒜 Θ) ↔
        ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦
          f (SRI * (L * (L * (SIIᴴ * SIT))) + SRI * (L * (Θ * (Lᵀ * SIT))))) 𝒜 Θ) := by
    intro f
    constructor
    · simpa [Matrix.mul_assoc, Matrix.mul_add] using
        exists_isMaxOn_iff_of_image_eq hE.image_eq hE.image_eq (fun Y ↦ f (SRI * Y))
    · have := exists_isMaxOn_iff_of_image_eq hE.image_eq hE.image_sep_eq (fun Y ↦ f (SRI * Y))
      rw [exists_mem_sep_iff, exists_mem_sep_iff] at this
      simpa [Matrix.mul_assoc, Matrix.mul_add] using this
  rw [← hrankT, ← hrankR, ← forall_reciprocalPerformsAsNonReciprocal_channel_iff h𝒜 (SRI * L)
    (Lᵀ * SIT) hH]
  constructor
  · intro hall g hopt
    have hg : ∀ W, g (SRI * (L * (L * (SIIᴴ * SIT))) + W - SRI * (L * (L * (SIIᴴ * SIT)))) =
        g W := fun W ↦ by rw [add_sub_cancel_left]
    have h1 := (key fun Y ↦ g (Y - SRI * (L * (L * (SIIᴴ * SIT))))).1.2
      (by simpa only [hg, Matrix.mul_assoc] using hopt)
    simpa only [hg, Matrix.mul_assoc] using
      (key fun Y ↦ g (Y - SRI * (L * (L * (SIIᴴ * SIT))))).2.1
        (hall (fun Y ↦ g (Y - SRI * (L * (L * (SIIᴴ * SIT))))) h1)
  · intro hall f hopt
    have := hall (fun W ↦ f (SRI * (L * (L * (SIIᴴ * SIT))) + W))
      (by simpa only [Matrix.mul_assoc] using (key f).1.1 hopt)
    exact (key f).2.2 (by simpa only [Matrix.mul_assoc] using this)

end Proposition9

section MutualCouplingRemarks

variable {M NT NR K : ℕ}
variable {𝒜 : Set (Matrix (Fin M) (Fin M) ℂ)} {rel : ∀ K : ℕ, Matrix (Fin K) (Fin K) ℂ → Prop}
variable {SII : Matrix (Fin M) (Fin M) ℂ}

/-! ### Metrics of the form `f(S_RI Φ(Θ))` with mutual coupling -/

/-- `Φ(Θ)ᵀ = Φ(Θᵀ)` for passive `Θ`, since `S_II` is symmetric. -/
lemma transpose_Φ (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef) {Θ : Matrix (Fin M) (Fin M) ℂ}
    (hΘ : Θ ∈ passiveSet (Fin M)) : (Φ SII Θ)ᵀ = Φ SII Θᵀ := by
  rw [Φ, Φ, transpose_mul, transpose_nonsing_inv, transpose_sub, transpose_one, transpose_mul,
    hSs.eq]
  have hU := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_mul hS (transpose_mem_passiveSet hΘ))
  have hV : IsUnit (1 - SII * Θᵀ).det := by rw [det_one_sub_mul_comm]; exact hU
  have hUA : (1 - Θᵀ * SII) * Θᵀ = Θᵀ * (1 - SII * Θᵀ) := by noncomm_ring
  calc Θᵀ * (1 - SII * Θᵀ)⁻¹ = (1 - Θᵀ * SII)⁻¹ * ((1 - Θᵀ * SII) * Θᵀ) * (1 - SII * Θᵀ)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hU, Matrix.one_mul]
    _ = (1 - Θᵀ * SII)⁻¹ * Θᵀ := by
        rw [hUA, ← Matrix.mul_assoc, Matrix.mul_assoc _ (1 - SII * Θᵀ), mul_nonsing_inv _ hV,
          Matrix.mul_one]

/-- With mutual coupling, a feasible RIS reproduces `Φ(Θ)ᵀ X` with a reciprocal RIS whenever
`Xᵀ Φ(Θ)ᵀ X` is symmetric. -/
theorem IsFeasible.reproduces_transpose_Φ (h𝒜 : IsFeasible 𝒜 rel) (hSs : SII.IsSymm)
    (hS : (1 - SIIᴴ * SII).PosDef) : Reproduces 𝒜 fun Θ ↦ (Φ SII Θ)ᵀ := by
  have hR := h𝒜.reproduces_Φ hSs hS
  refine ⟨fun Θ hΘ hΘs ↦ (hR.1 Θ hΘ hΘs).transpose, fun Θ hΘ K X hX ↦ ?_⟩
  dsimp only at hX ⊢
  rw [transpose_Φ hSs hS (h𝒜.subset_passiveSet hΘ)] at hX ⊢
  obtain ⟨Θs, hΘs, hΘss, hX'⟩ := hR.2 Θᵀ (h𝒜.transpose_mem Θ hΘ) X hX
  refine ⟨Θs, hΘs, hΘss, ?_⟩
  rwa [transpose_Φ hSs hS (h𝒜.subset_passiveSet hΘs), hΘss.eq]

/-- Analogue of **Proposition 8** for metrics of the form `f(S_RI Φ(Θ))`: reciprocal RIS performs
as non-reciprocal RIS if and only if some optimal non-reciprocal RIS `Θ⋆` makes the round-trip
channel `S_RI Φ(Θ⋆) S_RIᵀ` from the receiving antennas back to themselves symmetric. -/
theorem reciprocalPerformsAsNonReciprocalMCRx_iff (h𝒜 : IsFeasible 𝒜 rel) (hSs : SII.IsSymm)
    (hS : (1 - SIIᴴ * SII).PosDef) (f : Matrix (Fin NR) (Fin M) ℂ → ℝ)
    (SRI : Matrix (Fin NR) (Fin M) ℂ) :
    (∃ Θ ∈ 𝒜, Θ.IsSymm ∧ IsMaxOn (fun Θ ↦ f (SRI * Φ SII Θ)) 𝒜 Θ) ↔
      ∃ Θ ∈ 𝒜, IsMaxOn (fun Θ ↦ f (SRI * Φ SII Θ)) 𝒜 Θ ∧ (SRI * Φ SII Θ * SRIᵀ).IsSymm := by
  rw [exists_symm_isMaxOn_iff (h𝒜.reproduces_transpose_Φ hSs hS) SRIᵀ _
    fun _ _ h ↦ by rw [mul_eq_of_transpose h]]
  refine exists_congr fun Θ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [transpose_transpose, ← isSymm_transpose_iff (A := SRI * Φ SII Θ * SRIᵀ)]
  simp [Matrix.mul_assoc]

/-! ### Precoding and combining with mutual coupling -/

/-- Analogue of **Definition 2** with mutual coupling: some optimal pair `(Θ⋆, F⋆)` maximizing
`g(F, Φ(Θ) S_IT F)` over `𝒜 × 𝓕` has a reciprocal RIS `Θ⋆`. -/
def ReciprocalPerformsAsNonReciprocalMCWithPrecoding (𝒜 : Set (Matrix (Fin M) (Fin M) ℂ))
    (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (SII : Matrix (Fin M) (Fin M) ℂ) (SIT : Matrix (Fin M) (Fin NT) ℂ)
    (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ)) : Prop :=
  ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ 𝓕,
    IsMaxOn (fun p ↦ g p.2 (Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)

/-- Analogue of **Proposition 4** with mutual coupling: reciprocal RIS performs as non-reciprocal
RIS if and only if some optimal pair `(Θ⋆, F⋆)` makes the round-trip channel
`F⋆ᵀ S_ITᵀ Φ(Θ⋆) S_IT F⋆` seen by the transmitted streams symmetric (eq. (64)). -/
theorem reciprocalPerformsAsNonReciprocalMCWithPrecoding_iff (h𝒜 : IsFeasible 𝒜 rel)
    (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef)
    (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (SIT : Matrix (Fin M) (Fin NT) ℂ) (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ)) :
    ReciprocalPerformsAsNonReciprocalMCWithPrecoding 𝒜 g SII SIT 𝓕 ↔
      ∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F) ∧
        (Fᵀ * SITᵀ * Φ SII Θ * SIT * F).IsSymm :=
  exists_symm_isMaxOn_prod_iff (h𝒜.reproduces_Φ hSs hS) SIT 𝓕 id _ fun _ _ _ h ↦ by
    simp only [id] at h; simp only [h]

/-- Analogue of **Corollary 2** with mutual coupling: if single-stream transmission is optimal,
then reciprocal RIS performs as non-reciprocal RIS. -/
theorem reciprocalPerformsAsNonReciprocalMCWithPrecoding_of_rank_eq_one (h𝒜 : IsFeasible 𝒜 rel)
    (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef)
    (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (SIT : Matrix (Fin M) (Fin NT) ℂ) (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
    (hopt : ∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕,
      IsMaxOn (fun p ↦ g p.2 (Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F) ∧ F.rank = 1) :
    ReciprocalPerformsAsNonReciprocalMCWithPrecoding 𝒜 g SII SIT 𝓕 := by
  obtain ⟨Θ, hΘ, F, hF, hmax, hrank⟩ := hopt
  refine (reciprocalPerformsAsNonReciprocalMCWithPrecoding_iff h𝒜 hSs hS g SIT 𝓕).2
    ⟨Θ, hΘ, F, hF, hmax, ?_⟩
  simpa [Matrix.mul_assoc] using
    isSymm_transpose_mul_mul_of_rank_le_one F hrank.le (SITᵀ * Φ SII Θ * SIT)

/-- Analogue of **Proposition 4** for receive combining with mutual coupling: with a combiner
`G ∈ 𝒢` and the metric `g(G, G S_RI Φ(Θ))`, reciprocal RIS performs as non-reciprocal RIS if and
only if some optimal pair `(Θ⋆, G⋆)` makes `G⋆ S_RI Φ(Θ⋆) S_RIᵀ G⋆ᵀ` symmetric. -/
theorem reciprocalPerformsAsNonReciprocalMCWithCombining_iff (h𝒜 : IsFeasible 𝒜 rel)
    (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef)
    (g : Matrix (Fin K) (Fin NR) ℂ → Matrix (Fin K) (Fin M) ℂ → ℝ)
    (SRI : Matrix (Fin NR) (Fin M) ℂ) (𝒢 : Set (Matrix (Fin K) (Fin NR) ℂ)) :
    (∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ G ∈ 𝒢,
      IsMaxOn (fun p ↦ g p.2 (p.2 * SRI * Φ SII p.1)) (𝒜 ×ˢ 𝒢) (Θ, G)) ↔
      ∃ Θ ∈ 𝒜, ∃ G ∈ 𝒢, IsMaxOn (fun p ↦ g p.2 (p.2 * SRI * Φ SII p.1)) (𝒜 ×ˢ 𝒢) (Θ, G) ∧
        (G * SRI * Φ SII Θ * SRIᵀ * Gᵀ).IsSymm := by
  rw [exists_symm_isMaxOn_prod_iff (h𝒜.reproduces_transpose_Φ hSs hS) SRIᵀ 𝒢 transpose _
    fun Θ Θ' G h ↦ ?_]
  · refine exists_congr fun Θ ↦ and_congr_right fun _ ↦ exists_congr fun G ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [← isSymm_transpose_iff (A := G * SRI * Φ SII Θ * SRIᵀ * Gᵀ)]
    simp [Matrix.mul_assoc]
  · have := congrArg transpose h
    simp only [transpose_mul, transpose_transpose] at this
    simp only [Matrix.mul_assoc] at this ⊢
    rw [this]

/-! ### Propositions 5 and 6 with mutual coupling -/

/-- Analogue of **Proposition 5** with mutual coupling: assume `S_II` symmetric,
`I - S_IIᴴ S_II` positive definite, `S_IT ≠ 0`, and `K ≥ 1`. Reciprocal RIS performs as
non-reciprocal RIS for every metric `g(F, Φ(Θ) S_IT F)` and every set of precoders if and only if
`K = 1` or `rank S_IT = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocalMCWithPrecoding_iff (h𝒜 : IsFeasible 𝒜 rel)
    (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef) (SIT : Matrix (Fin M) (Fin NT) ℂ)
    (hSIT : SIT ≠ 0) (hK : K ≠ 0) :
    (∀ (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
      (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ),
      (∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) →
        ReciprocalPerformsAsNonReciprocalMCWithPrecoding 𝒜 g SII SIT 𝓕) ↔
      K = 1 ∨ SIT.rank = 1 := by
  obtain ⟨L, hE⟩ := exists_equivalentSystem h𝒜 hSs hS SIT
  have hLt : IsUnit Lᵀ.det := by rw [det_transpose]; exact hE.isUnit_det
  have hrank : (Lᵀ * SIT).rank = SIT.rank := rank_mul_eq_right_of_isUnit_det _ _ hLt
  have hH : Lᵀ * SIT ≠ 0 := fun h ↦ hSIT (by
    rw [← Matrix.one_mul SIT, ← nonsing_inv_mul _ hLt, Matrix.mul_assoc, h, Matrix.mul_zero])
  -- the metric `g(F, Φ(Θ) S_IT F)` is the metric `g(F, c F + L Θ̃ H̃_T F)` of the equivalent system
  have key : ∀ (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
      (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ),
      ((∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) ↔
        ∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (L * (L * (SIIᴴ * (SIT * p.2))) +
          L * (p.1 * (Lᵀ * (SIT * p.2))))) (𝒜 ×ˢ 𝓕) (Θ, F)) ∧
      (ReciprocalPerformsAsNonReciprocalMCWithPrecoding 𝒜 g SII SIT 𝓕 ↔
        ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (L * (L * (SIIᴴ * (SIT * p.2))) +
          L * (p.1 * (Lᵀ * (SIT * p.2))))) (𝒜 ×ˢ 𝓕) (Θ, F)) := by
    intro 𝓕 g
    constructor
    · simpa [Matrix.mul_assoc, Matrix.add_mul] using
        exists_isMaxOn_prod_iff_of_image_eq hE.image_eq hE.image_eq 𝓕 (fun F Y ↦ g F (Y * F))
    · have := exists_isMaxOn_prod_iff_of_image_eq hE.image_eq hE.image_sep_eq 𝓕
        (fun F Y ↦ g F (Y * F))
      rw [exists_mem_sep_iff, exists_mem_sep_iff] at this
      rw [ReciprocalPerformsAsNonReciprocalMCWithPrecoding]
      simpa [Matrix.mul_assoc, Matrix.add_mul] using this
  rw [← hrank, ← forall_reciprocalPerformsAsNonReciprocalWithPrecoding_iff h𝒜 (Lᵀ * SIT) hH hK]
  constructor
  · intro hall 𝓕 g hopt
    have hg : ∀ F Z, g F (L⁻¹ * (L * (L * (SIIᴴ * (SIT * F))) + L * Z -
        L * (L * (SIIᴴ * (SIT * F))))) = g F Z := fun F Z ↦ by
      rw [add_sub_cancel_left, ← Matrix.mul_assoc, nonsing_inv_mul _ hE.isUnit_det,
        Matrix.one_mul]
    set g' := fun F Y ↦ g F (L⁻¹ * (Y - L * (L * (SIIᴴ * (SIT * F)))))
    have h1 := (key 𝓕 g').1.2 (by simpa only [g', hg, Matrix.mul_assoc] using hopt)
    have h2 := (key 𝓕 g').2.1 (hall 𝓕 g' h1)
    simp only [g', hg] at h2
    rw [ReciprocalPerformsAsNonReciprocalWithPrecoding]
    simpa only [Matrix.mul_assoc] using h2
  · intro hall 𝓕 g hopt
    have := hall 𝓕 (fun F Z ↦ g F (L * (L * (SIIᴴ * (SIT * F))) + L * Z))
      (by simpa only [Matrix.mul_assoc] using (key 𝓕 g).1.1 hopt)
    rw [ReciprocalPerformsAsNonReciprocalWithPrecoding] at this
    exact (key 𝓕 g).2.2 (by simpa only [Matrix.mul_assoc] using this)

/-- Analogue of **Proposition 6** with mutual coupling: assume `S_II` symmetric,
`I - S_IIᴴ S_II` positive definite, `S_RI (I - S_IIᴴ S_II)⁻¹ S_IT* ≠ 0`, and `K ≥ 1`. Reciprocal
RIS performs as non-reciprocal RIS for every metric `g(F, S_RI Φ(Θ) S_IT F)` and every set of
precoders if and only if `K = 1`, `rank S_IT = 1`, or `rank S_RI = 1`. -/
theorem forall_reciprocalPerformsAsNonReciprocalMCWithPrecoding_channel_iff
    (h𝒜 : IsFeasible 𝒜 rel) (hSs : SII.IsSymm) (hS : (1 - SIIᴴ * SII).PosDef)
    (SRI : Matrix (Fin NR) (Fin M) ℂ) (SIT : Matrix (Fin M) (Fin NT) ℂ)
    (h : SRI * (1 - SIIᴴ * SII)⁻¹ * cj SIT ≠ 0) (hK : K ≠ 0) :
    (∀ (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
      (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin NR) (Fin K) ℂ → ℝ),
      (∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕,
        IsMaxOn (fun p ↦ g p.2 (SRI * Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) →
        ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ 𝓕,
          IsMaxOn (fun p ↦ g p.2 (SRI * Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) ↔
      K = 1 ∨ SIT.rank = 1 ∨ SRI.rank = 1 := by
  obtain ⟨L, hE⟩ := exists_equivalentSystem h𝒜 hSs hS SIT
  have hLt : IsUnit Lᵀ.det := by rw [det_transpose]; exact hE.isUnit_det
  have hrankT : (Lᵀ * SIT).rank = SIT.rank := rank_mul_eq_right_of_isUnit_det _ _ hLt
  have hrankR : (SRI * L).rank = SRI.rank := rank_mul_eq_left_of_isUnit_det _ _ hE.isUnit_det
  have hH : SRI * L * cj (Lᵀ * SIT) ≠ 0 := by
    rwa [cj_mul, hE.cj_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc SRI, hE.mul_self]
  -- the metric `g(F, S_RI Φ(Θ) S_IT F)` is the metric `g(F, d F + H̃_R Θ̃ H̃_T F)` of the
  -- equivalent system
  have key : ∀ (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
      (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin NR) (Fin K) ℂ → ℝ),
      ((∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕,
        IsMaxOn (fun p ↦ g p.2 (SRI * Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) ↔
        ∃ Θ ∈ 𝒜, ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (SRI * (L * (L * (SIIᴴ * (SIT * p.2)))) +
          SRI * (L * (p.1 * (Lᵀ * (SIT * p.2)))))) (𝒜 ×ˢ 𝓕) (Θ, F)) ∧
      ((∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ 𝓕,
        IsMaxOn (fun p ↦ g p.2 (SRI * Φ SII p.1 * SIT * p.2)) (𝒜 ×ˢ 𝓕) (Θ, F)) ↔
        ∃ Θ ∈ 𝒜, Θ.IsSymm ∧ ∃ F ∈ 𝓕, IsMaxOn (fun p ↦ g p.2 (SRI * (L * (L * (SIIᴴ *
          (SIT * p.2)))) + SRI * (L * (p.1 * (Lᵀ * (SIT * p.2)))))) (𝒜 ×ˢ 𝓕) (Θ, F)) := by
    intro 𝓕 g
    constructor
    · simpa [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add] using
        exists_isMaxOn_prod_iff_of_image_eq hE.image_eq hE.image_eq 𝓕
          (fun F Y ↦ g F (SRI * Y * F))
    · have := exists_isMaxOn_prod_iff_of_image_eq hE.image_eq hE.image_sep_eq 𝓕
        (fun F Y ↦ g F (SRI * Y * F))
      rw [exists_mem_sep_iff, exists_mem_sep_iff] at this
      simpa [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add] using this
  rw [← hrankT, ← hrankR, ← forall_reciprocalPerformsAsNonReciprocalWithPrecoding_channel_iff
    h𝒜 (SRI * L) (Lᵀ * SIT) hH hK]
  constructor
  · intro hall 𝓕 g hopt
    have hg : ∀ F W, g F (SRI * (L * (L * (SIIᴴ * (SIT * F)))) + W -
        SRI * (L * (L * (SIIᴴ * (SIT * F))))) = g F W := fun F W ↦ by rw [add_sub_cancel_left]
    set g' := fun F Y ↦ g F (Y - SRI * (L * (L * (SIIᴴ * (SIT * F)))))
    have h1 := (key 𝓕 g').1.2 (by simpa only [g', hg, Matrix.mul_assoc] using hopt)
    have h2 := (key 𝓕 g').2.1 (hall 𝓕 g' h1)
    simp only [g', hg] at h2
    simpa only [Matrix.mul_assoc] using h2
  · intro hall 𝓕 g hopt
    have := hall 𝓕 (fun F W ↦ g F (SRI * (L * (L * (SIIᴴ * (SIT * F)))) + W))
      (by simpa only [Matrix.mul_assoc] using (key 𝓕 g).1.1 hopt)
    exact (key 𝓕 g).2.2 (by simpa only [Matrix.mul_assoc] using this)

end MutualCouplingRemarks

/-! ## The results of the paper (Table I)

The results above are stated for any feasible set `𝒜` of scattering matrices. Here they are
restated in the setting of the paper: lossless RIS (`𝒰 = unitaryGroup (Fin M) ℂ`) in Sections III,
IV and VI, and passive RIS (`Ū = passiveSet (Fin M)`) in Section V. Lemmas 1, 2 and 3 are already
stated in this form (`exists_unitary_mul_eq_iff`, `exists_symmUnitary_mul_eq_iff`,
`exists_passive_mul_eq_iff` and `exists_symmPassive_mul_eq_iff`). In Section VI, `‖S_II‖` is the
spectral norm and `L` is the positive square root `CFC.sqrt` of `(I - S_IIᴴ S_II)⁻¹`. -/

namespace Paper

variable {M NT NR K : ℕ}

/-- **Proposition 1.** -/
theorem proposition1 (f : Matrix (Fin M) (Fin NT) ℂ → ℝ) (HT : Matrix (Fin M) (Fin NT) ℂ) :
    ReciprocalPerformsAsNonReciprocal (unitaryGroup (Fin M) ℂ) f HT ↔
      ∃ Θ ∈ unitaryGroup (Fin M) ℂ,
        IsMaxOn (fun Θ ↦ f (Θ * HT)) (unitaryGroup (Fin M) ℂ) Θ ∧ (HTᵀ * Θ * HT).IsSymm :=
  reciprocalPerformsAsNonReciprocal_iff isFeasible_unitaryGroup f HT

/-- **Corollary 1.** -/
theorem corollary1 (f : Matrix (Fin M) (Fin NT) ℂ → ℝ) (HT : Matrix (Fin M) (Fin NT) ℂ)
    (hHT : HT.rank = 1)
    (hopt : ∃ Θ ∈ unitaryGroup (Fin M) ℂ,
      IsMaxOn (fun Θ ↦ f (Θ * HT)) (unitaryGroup (Fin M) ℂ) Θ) :
    ReciprocalPerformsAsNonReciprocal (unitaryGroup (Fin M) ℂ) f HT :=
  reciprocalPerformsAsNonReciprocal_of_rank_eq_one isFeasible_unitaryGroup f HT hHT hopt

/-- **Proposition 2.** -/
theorem proposition2 (HT : Matrix (Fin M) (Fin NT) ℂ) (hHT : HT ≠ 0) :
    (∀ f : Matrix (Fin M) (Fin NT) ℂ → ℝ,
      (∃ Θ ∈ unitaryGroup (Fin M) ℂ, IsMaxOn (fun Θ ↦ f (Θ * HT)) (unitaryGroup (Fin M) ℂ) Θ) →
        ReciprocalPerformsAsNonReciprocal (unitaryGroup (Fin M) ℂ) f HT) ↔ HT.rank = 1 :=
  forall_reciprocalPerformsAsNonReciprocal_iff isFeasible_unitaryGroup HT hHT

/-- **Proposition 3.** -/
theorem proposition3 (HR : Matrix (Fin NR) (Fin M) ℂ) (HT : Matrix (Fin M) (Fin NT) ℂ)
    (h : HR * cj HT ≠ 0) :
    (∀ f : Matrix (Fin NR) (Fin NT) ℂ → ℝ,
      (∃ Θ ∈ unitaryGroup (Fin M) ℂ,
        IsMaxOn (fun Θ ↦ f (HR * Θ * HT)) (unitaryGroup (Fin M) ℂ) Θ) →
        ∃ Θ ∈ unitaryGroup (Fin M) ℂ, Θ.IsSymm ∧
          IsMaxOn (fun Θ ↦ f (HR * Θ * HT)) (unitaryGroup (Fin M) ℂ) Θ) ↔
      HT.rank = 1 ∨ HR.rank = 1 :=
  forall_reciprocalPerformsAsNonReciprocal_channel_iff isFeasible_unitaryGroup HR HT h

/-- **Proposition 4.** -/
theorem proposition4 (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (HT : Matrix (Fin M) (Fin NT) ℂ) (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ)) :
    ReciprocalPerformsAsNonReciprocalWithPrecoding (unitaryGroup (Fin M) ℂ) g HT 𝓕 ↔
      ∃ Θ ∈ unitaryGroup (Fin M) ℂ, ∃ F ∈ 𝓕,
        IsMaxOn (fun p ↦ g p.2 (p.1 * HT * p.2)) (unitaryGroup (Fin M) ℂ ×ˢ 𝓕) (Θ, F) ∧
          (Fᵀ * HTᵀ * Θ * HT * F).IsSymm :=
  reciprocalPerformsAsNonReciprocalWithPrecoding_iff isFeasible_unitaryGroup g HT 𝓕

/-- **Corollary 2.** -/
theorem corollary2 (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (HT : Matrix (Fin M) (Fin NT) ℂ) (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
    (hopt : ∃ Θ ∈ unitaryGroup (Fin M) ℂ, ∃ F ∈ 𝓕,
      IsMaxOn (fun p ↦ g p.2 (p.1 * HT * p.2)) (unitaryGroup (Fin M) ℂ ×ˢ 𝓕) (Θ, F) ∧
        F.rank = 1) :
    ReciprocalPerformsAsNonReciprocalWithPrecoding (unitaryGroup (Fin M) ℂ) g HT 𝓕 :=
  reciprocalPerformsAsNonReciprocalWithPrecoding_of_rank_eq_one isFeasible_unitaryGroup g HT 𝓕
    hopt

/-- **Proposition 5** (for `K ≥ 1` streams). -/
theorem proposition5 (HT : Matrix (Fin M) (Fin NT) ℂ) (hHT : HT ≠ 0) (hK : K ≠ 0) :
    (∀ (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
      (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ),
      (∃ Θ ∈ unitaryGroup (Fin M) ℂ, ∃ F ∈ 𝓕,
        IsMaxOn (fun p ↦ g p.2 (p.1 * HT * p.2)) (unitaryGroup (Fin M) ℂ ×ˢ 𝓕) (Θ, F)) →
        ReciprocalPerformsAsNonReciprocalWithPrecoding (unitaryGroup (Fin M) ℂ) g HT 𝓕) ↔
      K = 1 ∨ HT.rank = 1 :=
  forall_reciprocalPerformsAsNonReciprocalWithPrecoding_iff isFeasible_unitaryGroup HT hHT hK

/-- **Proposition 6** (for `K ≥ 1` streams). -/
theorem proposition6 (HR : Matrix (Fin NR) (Fin M) ℂ) (HT : Matrix (Fin M) (Fin NT) ℂ)
    (h : HR * cj HT ≠ 0) (hK : K ≠ 0) :
    (∀ (𝓕 : Set (Matrix (Fin NT) (Fin K) ℂ))
      (g : Matrix (Fin NT) (Fin K) ℂ → Matrix (Fin NR) (Fin K) ℂ → ℝ),
      (∃ Θ ∈ unitaryGroup (Fin M) ℂ, ∃ F ∈ 𝓕,
        IsMaxOn (fun p ↦ g p.2 (HR * p.1 * HT * p.2)) (unitaryGroup (Fin M) ℂ ×ˢ 𝓕) (Θ, F)) →
        ∃ Θ ∈ unitaryGroup (Fin M) ℂ, Θ.IsSymm ∧ ∃ F ∈ 𝓕,
          IsMaxOn (fun p ↦ g p.2 (HR * p.1 * HT * p.2)) (unitaryGroup (Fin M) ℂ ×ˢ 𝓕)
            (Θ, F)) ↔
      K = 1 ∨ HT.rank = 1 ∨ HR.rank = 1 :=
  forall_reciprocalPerformsAsNonReciprocalWithPrecoding_channel_iff isFeasible_unitaryGroup HR
    HT h hK

/-- **Proposition 7.** -/
theorem proposition7 (f : Matrix (Fin M) (Fin NT) ℂ → ℝ) (HT : Matrix (Fin M) (Fin NT) ℂ) :
    ReciprocalPerformsAsNonReciprocal (passiveSet (Fin M)) f HT ↔
      ∃ Θ ∈ passiveSet (Fin M),
        IsMaxOn (fun Θ ↦ f (Θ * HT)) (passiveSet (Fin M)) Θ ∧ (HTᵀ * Θ * HT).IsSymm :=
  reciprocalPerformsAsNonReciprocal_iff isFeasible_passiveSet f HT

open scoped Matrix.Norms.L2Operator in
/-- **Lemma 4.** -/
theorem lemma4 {SII : Matrix (Fin M) (Fin M) ℂ} (hSs : SII.IsSymm) (hS : ‖SII‖ < 1)
    (SIT : Matrix (Fin M) (Fin NT) ℂ) :
    let L := CFC.sqrt (1 - SIIᴴ * SII)⁻¹
    (fun Θ ↦ Φ SII Θ * SIT) '' unitaryGroup (Fin M) ℂ =
        (fun Θ ↦ L * L * SIIᴴ * SIT + L * Θ * (Lᵀ * SIT)) '' unitaryGroup (Fin M) ℂ ∧
      (fun Θ ↦ Φ SII Θ * SIT) '' {Θ ∈ (unitaryGroup (Fin M) ℂ : Set _) | Θ.IsSymm} =
        (fun Θ ↦ L * L * SIIᴴ * SIT + L * Θ * (Lᵀ * SIT)) ''
          {Θ ∈ (unitaryGroup (Fin M) ℂ : Set _) | Θ.IsSymm} :=
  have hP := posDef_one_sub_of_norm_lt_one hS
  image_Φ_mul_eq isFeasible_unitaryGroup hSs hP (CFC.sqrt_nonneg _).isSelfAdjoint
    (CFC.sqrt_mul_sqrt_self _ hP.inv.posSemidef.nonneg) SIT

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 8.** -/
theorem proposition8 {SII : Matrix (Fin M) (Fin M) ℂ} (hSs : SII.IsSymm) (hS : ‖SII‖ < 1)
    (f : Matrix (Fin M) (Fin NT) ℂ → ℝ) (SIT : Matrix (Fin M) (Fin NT) ℂ) :
    ReciprocalPerformsAsNonReciprocalMC (unitaryGroup (Fin M) ℂ) f SII SIT ↔
      ∃ Θ ∈ unitaryGroup (Fin M) ℂ,
        IsMaxOn (fun Θ ↦ f (Φ SII Θ * SIT)) (unitaryGroup (Fin M) ℂ) Θ ∧
          (SITᵀ * Φ SII Θ * SIT).IsSymm :=
  reciprocalPerformsAsNonReciprocalMC_iff isFeasible_unitaryGroup hSs
    (posDef_one_sub_of_norm_lt_one hS) f SIT

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 9(a).** -/
theorem proposition9a {SII : Matrix (Fin M) (Fin M) ℂ} (hSs : SII.IsSymm) (hS : ‖SII‖ < 1)
    (SIT : Matrix (Fin M) (Fin NT) ℂ) (hSIT : SIT ≠ 0) :
    (∀ f : Matrix (Fin M) (Fin NT) ℂ → ℝ,
      (∃ Θ ∈ unitaryGroup (Fin M) ℂ,
        IsMaxOn (fun Θ ↦ f (Φ SII Θ * SIT)) (unitaryGroup (Fin M) ℂ) Θ) →
        ReciprocalPerformsAsNonReciprocalMC (unitaryGroup (Fin M) ℂ) f SII SIT) ↔
      SIT.rank = 1 :=
  forall_reciprocalPerformsAsNonReciprocalMC_iff isFeasible_unitaryGroup hSs
    (posDef_one_sub_of_norm_lt_one hS) SIT hSIT

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 9(b).** -/
theorem proposition9b {SII : Matrix (Fin M) (Fin M) ℂ} (hSs : SII.IsSymm) (hS : ‖SII‖ < 1)
    (SRI : Matrix (Fin NR) (Fin M) ℂ) (SIT : Matrix (Fin M) (Fin NT) ℂ)
    (h : SRI * (1 - SIIᴴ * SII)⁻¹ * cj SIT ≠ 0) :
    (∀ f : Matrix (Fin NR) (Fin NT) ℂ → ℝ,
      (∃ Θ ∈ unitaryGroup (Fin M) ℂ,
        IsMaxOn (fun Θ ↦ f (SRI * Φ SII Θ * SIT)) (unitaryGroup (Fin M) ℂ) Θ) →
        ∃ Θ ∈ unitaryGroup (Fin M) ℂ, Θ.IsSymm ∧
          IsMaxOn (fun Θ ↦ f (SRI * Φ SII Θ * SIT)) (unitaryGroup (Fin M) ℂ) Θ) ↔
      SIT.rank = 1 ∨ SRI.rank = 1 :=
  forall_reciprocalPerformsAsNonReciprocalMC_channel_iff isFeasible_unitaryGroup hSs
    (posDef_one_sub_of_norm_lt_one hS) SRI SIT h

end Paper

end ReciprocalRISJournal
