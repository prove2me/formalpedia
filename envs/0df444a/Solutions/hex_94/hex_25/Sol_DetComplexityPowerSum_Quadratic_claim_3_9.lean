-- Prove2me | solution 1 for DetComplexityPowerSum.Quadratic.claim_3_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:54:54.552571+00:00
-- url     : https://prove2.me/submissions/283cd460-d0de-45e9-bd81-831ee8d03d7d

import Mathlib
import Definitions.hex_9a.hex_1c.Def_PermanentCubic
import Definitions.hex_f1.hex_20.Def_DetComplexityPowerSum_Quadratic_ProxySystem
open OAI.PermanentBorder

open DetComplexityPowerSum.Quadratic

namespace P2M_9425b25e

open Matrix MvPolynomial

/-- Leibniz rule for a finite product. -/
theorem derivation_prod {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (D : Derivation A R R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    simp only [smul_eq_mul]
    rw [add_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hai : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- Jacobi's formula for a derivation: `D (det P) = tr (adj P · D P)`. -/
theorem derivation_det {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (D : Derivation A R R) {m : ℕ} (P : Matrix (Fin m) (Fin m) R) :
    D P.det = ∑ i, ∑ k, P.adjugate i k * D (P k i) := by
  have key : ∀ i, ∑ k, P.adjugate i k * D (P k i) =
      (P.updateCol i (fun k => D (P k i))).det := by
    intro i
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [mulVec, dotProduct]
  simp_rw [key]
  rw [det_apply', map_sum]
  simp_rw [det_apply']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Derivation.leibniz, derivation_prod, Derivation.map_intCast, smul_zero, add_zero,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), updateCol_self,
    Finset.prod_congr rfl (fun j hj => updateCol_ne (Finset.ne_of_mem_erase hj))]
  ring

/-- The polynomial matrix `M₀ + ∑ Xᵥ Mᵥ`. -/
noncomputable def polyMat {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℂ) :=
  fun i j => C (M₀ i j) + ∑ v, C (M v i j) * X v

theorem affine_eq_det {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    affineMatrixPolynomial m M₀ M = (polyMat M₀ M).det := rfl

theorem mapMatrix_polyMat {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) :
    (eval a).mapMatrix (polyMat M₀ M) = pencil M₀ M a := by
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, polyMat, pencil, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, eval_add, eval_C, eval_sum, eval_mul, eval_X]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem eval_affine {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) :
    eval a (affineMatrixPolynomial m M₀ M) = (pencil M₀ M a).det := by
  rw [affine_eq_det, RingHom.map_det, mapMatrix_polyMat]

/-- Partial derivatives of `det (M₀ + ∑ xᵥ Mᵥ)` at `a`: `tr (adj M(a) · Mₗ)`. -/
theorem eval_pderiv_affine {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) (l : Fin n) :
    eval a (pderiv l (affineMatrixPolynomial m M₀ M)) =
      ∑ i, ∑ k, (pencil M₀ M a).adjugate i k * M l k i := by
  have hadj : ∀ i k, eval a ((polyMat M₀ M).adjugate i k) = (pencil M₀ M a).adjugate i k := by
    intro i k
    rw [← mapMatrix_polyMat M₀ M a, ← RingHom.map_adjugate]
    rfl
  have hder : ∀ k i, eval a (pderiv l (polyMat M₀ M k i)) = M l k i := by
    intro k i
    simp [polyMat, pderiv_X, Pi.single_apply]
  rw [affine_eq_det, derivation_det (pderiv l) (polyMat M₀ M), map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, hadj, hder]

theorem ker_span {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) (hrank : B.rank + 1 = m)
    (v : Fin m → ℂ) (hv : v ≠ 0) (hBv : B *ᵥ v = 0) (w : Fin m → ℂ) (hw : B *ᵥ w = 0) :
    ∃ c : ℂ, w = c • v := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hr : Module.finrank ℂ (LinearMap.range B.mulVecLin) = B.rank := rfl
  rw [hr, Module.finrank_fin_fun] at h1
  have hk : Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 1 := by omega
  have hvk : v ∈ LinearMap.ker B.mulVecLin := by simpa [LinearMap.mem_ker] using hBv
  have hwk : w ∈ LinearMap.ker B.mulVecLin := by simpa [LinearMap.mem_ker] using hw
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hvk⟩ : LinearMap.ker B.mulVecLin)
    (by simpa using hv)).mp hk ⟨w, hwk⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

theorem adj_ne_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 1 = m) :
    A.adjugate ≠ 0 := by
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form A
  intro hA
  have h1 : (V * A * U).adjugate = 0 := by
    rw [adjugate_mul_distrib, adjugate_mul_distrib, hA]; simp
  rw [hVU, adjugate_submatrix_equiv_self, ← diagonal_one, ← diagonal_zero, fromBlocks_diagonal,
    adjugate_diagonal] at h1
  have hpos : 0 < Fintype.card (Fin m) - A.rank := by simp; omega
  set i0 : Fin A.rank ⊕ Fin (Fintype.card (Fin m) - A.rank) := Sum.inr ⟨0, hpos⟩ with hi0
  have := congrFun (congrFun h1 (e.symm i0)) (e.symm i0)
  simp only [submatrix_apply, Equiv.apply_symm_apply, diagonal_apply_eq, Matrix.zero_apply] at this
  rw [Finset.prod_eq_zero_iff] at this
  obtain ⟨j, hj, hj0⟩ := this
  rcases j with k | k
  · simp at hj0
  · apply (Finset.mem_erase.mp hj).1
    rw [hi0, Sum.inr.injEq]
    ext
    have := k.isLt
    simp only [Fintype.card_fin] at this
    dsimp only
    omega

/-- Claim 3.2: a corank-one matrix has adjugate `λ v uᵀ` with `λ ≠ 0`. -/
theorem adj_main {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 1 = m)
    (u v : Fin m → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hleft : u ᵥ* A = 0) (hright : A *ᵥ v = 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ A.adjugate = lam • vecMulVec v u := by
  have hdet : A.det = 0 := by
    by_contra h
    have := Matrix.rank_of_det_ne_zero h
    simp at this
    omega
  have hAadj : A * A.adjugate = 0 := by rw [mul_adjugate, hdet, zero_smul]
  have hadjA : A.adjugate * A = 0 := by rw [adjugate_mul, hdet, zero_smul]
  have hcol : ∀ j, ∃ c : ℂ, (fun i => A.adjugate i j) = c • v := by
    intro j
    apply ker_span A hrank v hv hright
    ext i
    have := congrFun (congrFun hAadj i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hrankT : Aᵀ.rank + 1 = m := by rw [rank_transpose]; exact hrank
  have hrow : ∀ i, ∃ d : ℂ, (fun j => A.adjugate i j) = d • u := by
    intro i
    apply ker_span Aᵀ hrankT u hu (by rw [mulVec_transpose]; exact hleft)
    ext k
    have := congrFun (congrFun hadjA i) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  choose c hc using hcol
  choose d hd using hrow
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := Function.ne_iff.mp hv
  have key : ∀ i j, A.adjugate i j = d i0 / v i0 * (v i * u j) := by
    intro i j
    have h1 := congrFun (hc j) i
    have h2 := congrFun (hc j) i0
    have h3 := congrFun (hd i0) j
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1]
    have hcj : c j = d i0 * u j / v i0 := by
      rw [eq_div_iff hi0, ← h2, ← h3]
    rw [hcj]
    field_simp
  refine ⟨d i0 / v i0, ?_, ?_⟩
  · intro h0
    apply adj_ne_zero A hrank
    ext i j
    rw [key, h0, zero_mul, Matrix.zero_apply]
  · ext i j
    rw [key, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

/-- Corollary 3.4. -/
theorem cor34 {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ)
    (hrank : (pencil M₀ M a).rank + 1 = m)
    (u v : Fin m → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hleft : u ᵥ* pencil M₀ M a = 0) (hright : pencil M₀ M a *ᵥ v = 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ i : Fin n,
      eval a (pderiv i (affineMatrixPolynomial m M₀ M)) = lam * (u ⬝ᵥ (M i *ᵥ v)) := by
  obtain ⟨lam, hlam, hadj⟩ := adj_main _ hrank u v hu hv hleft hright
  refine ⟨lam, hlam, fun l => ?_⟩
  rw [eval_pderiv_affine, hadj]
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

/-- A singular `m × m` matrix has rank at most `m - 1`. -/
theorem rank_succ_le_of_det_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (h : A.det = 0) :
    A.rank + 1 ≤ m := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hr : Module.finrank ℂ (LinearMap.range A.mulVecLin) = A.rank := rfl
  rw [hr, Module.finrank_fin_fun] at h1
  have hvk : v ∈ LinearMap.ker A.mulVecLin := by simpa [LinearMap.mem_ker] using hAv
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨v, hvk⟩, by simpa using hv⟩
  omega

/-- If `rank A ≤ m - 2` then `adj A = 0`. -/
theorem adj_eq_zero_of_rank {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 2 ≤ m) :
    A.adjugate = 0 := by
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form A
  have hVd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hA : A = V⁻¹ * (V * A * U) * U⁻¹ := by
    rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ hVd, one_mul, mul_assoc,
      mul_nonsing_inv _ hUd, mul_one]
  have hD : (fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ) 0 0
      (0 : Matrix (Fin (Fintype.card (Fin m) - A.rank)) (Fin (Fintype.card (Fin m) - A.rank)) ℂ))
      = diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => 0)) := by
    rw [← fromBlocks_diagonal, diagonal_one, diagonal_zero]
  have hpos : 2 ≤ Fintype.card (Fin m) - A.rank := by simp; omega
  have h1 : (V * A * U).adjugate = 0 := by
    rw [hVU, adjugate_submatrix_equiv_self, hD, adjugate_diagonal]
    ext i j
    simp only [submatrix_apply, diagonal_apply, Matrix.zero_apply]
    split_ifs with h
    · apply Finset.prod_eq_zero_iff.mpr
      let k0 : Fin (Fintype.card (Fin m) - A.rank) := ⟨0, by omega⟩
      let k1 : Fin (Fintype.card (Fin m) - A.rank) := ⟨1, by omega⟩
      have hk01 : k0 ≠ k1 := by
        intro h'
        have := congrArg Fin.val h'
        simp [k0, k1] at this
      by_cases hk : e i = Sum.inr k0
      · refine ⟨Sum.inr k1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
        rw [hk]
        intro h'
        exact hk01 (Sum.inr_injective h').symm
      · exact ⟨Sum.inr k0, Finset.mem_erase.mpr ⟨fun h' => hk h'.symm, Finset.mem_univ _⟩,
          by simp⟩
    · rfl
  rw [hA, adjugate_mul_distrib, adjugate_mul_distrib, h1]
  simp

/-- Claim 3.5, first part. -/
theorem part1 {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ)
    (h0 : eval a (affineMatrixPolynomial m M₀ M) = 0)
    (h1 : ∃ i : Fin n, eval a (pderiv i (affineMatrixPolynomial m M₀ M)) ≠ 0) :
    (pencil M₀ M a).rank + 1 = m := by
  have hdet : (pencil M₀ M a).det = 0 := by
    rw [← eval_affine]; exact h0
  have hle := rank_succ_le_of_det_eq_zero _ hdet
  by_contra hne
  have h2 : (pencil M₀ M a).rank + 2 ≤ m := by omega
  have hadj := adj_eq_zero_of_rank _ h2
  obtain ⟨l, hl⟩ := h1
  apply hl
  rw [eval_pderiv_affine, hadj]
  simp

/-- Partial derivatives of the power sum. -/
theorem eval_pderiv_powerSum (n : ℕ) (a : Fin n → ℂ) (i : Fin n) :
    eval a (pderiv i (powerSum n)) = (n : ℂ) * a i ^ (n - 1) := by
  simp [powerSum, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]

/-- The penultimate partial derivative is nonzero at a point with `a_{n-1} = 1`. -/
theorem penult_eval {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (hn : 2 ≤ n)
    (hrep : affineMatrixPolynomial m M₀ M = powerSum n) (a : Fin n → ℂ)
    (ha1 : ∀ j : Fin n, IsPenultimate j → a j = 1) :
    eval a (pderiv (⟨n - 2, by omega⟩ : Fin n) (affineMatrixPolynomial m M₀ M)) ≠ 0 := by
  have h1 : a ⟨n - 2, by omega⟩ = 1 := ha1 _ (by simp only [IsPenultimate]; omega)
  rw [hrep, eval_pderiv_powerSum, h1, one_pow, mul_one]
  exact_mod_cast (show n ≠ 0 by omega)

/-- Corank one at every point with `F(a) = 0` and `a_{n-1} = 1`. -/
theorem rank_of {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (hn : 2 ≤ n)
    (hrep : affineMatrixPolynomial m M₀ M = powerSum n) (a : Fin n → ℂ)
    (hF : (pencil M₀ M a).det = 0)
    (ha1 : ∀ j : Fin n, IsPenultimate j → a j = 1) :
    (pencil M₀ M a).rank + 1 = m :=
  part1 M₀ M a (by rw [eval_affine]; exact hF) ⟨_, penult_eval M₀ M hn hrep a ha1⟩

/-- A normalized right-kernel vector of a corank-one matrix is unique. -/
theorem uniq_right {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 1 = m)
    (h c c' : Fin m → ℂ) (hc0 : c ≠ 0) (hc : A *ᵥ c = 0) (hc' : A *ᵥ c' = 0)
    (hh : h ⬝ᵥ c = 1) (hh' : h ⬝ᵥ c' = 1) : c' = c := by
  obtain ⟨μ, hμ⟩ := ker_span A hrank c hc0 hc c' hc'
  rw [hμ, dotProduct_smul, hh, smul_eq_mul, mul_one] at hh'
  rw [hμ, hh', one_smul]

/-- A normalized left-kernel vector of a corank-one matrix is unique. -/
theorem uniq_left {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 1 = m)
    (g b b' : Fin m → ℂ) (hb0 : b ≠ 0) (hb : b ᵥ* A = 0) (hb' : b' ᵥ* A = 0)
    (hg : g ⬝ᵥ b = 1) (hg' : g ⬝ᵥ b' = 1) : b' = b := by
  have hrankT : Aᵀ.rank + 1 = m := by rw [rank_transpose]; exact hrank
  exact uniq_right Aᵀ hrankT g b b' hb0 (by rw [mulVec_transpose]; exact hb)
    (by rw [mulVec_transpose]; exact hb') hg hg'

/-- Claim 3.9. -/
theorem main {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (hn : 2 ≤ n)
    (hrep : affineMatrixPolynomial m M₀ M = powerSum n)
    (g h : Fin m → ℂ) (hgh : NormalizesKernels M₀ M g h)
    {a : Fin n → ℂ} (ha : a ∈ polarSlice n) :
    ∃! p : (Fin m → ℂ) × (Fin m → ℂ), (a, p.1, p.2) ∈ proxySystem M₀ M g h := by
  obtain ⟨hF, ha1, hder⟩ := ha
  have hdet : (pencil M₀ M a).det = 0 := by rw [← eval_affine, hrep]; exact hF
  have hrank := rank_of M₀ M hn hrep a hdet ha1
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hgu : g ⬝ᵥ u ≠ 0 := hgh.1 u ⟨a, ⟨hF, ha1, hder⟩, hu0, hu⟩
  have hhv : h ⬝ᵥ v ≠ 0 := hgh.2 v ⟨a, ⟨hF, ha1, hder⟩, hv0, hv⟩
  set b : Fin m → ℂ := (g ⬝ᵥ u)⁻¹ • u with hbdef
  set c : Fin m → ℂ := (h ⬝ᵥ v)⁻¹ • v with hcdef
  have hb : b ᵥ* pencil M₀ M a = 0 := by rw [hbdef, smul_vecMul, hu, smul_zero]
  have hc : pencil M₀ M a *ᵥ c = 0 := by rw [hcdef, mulVec_smul, hv, smul_zero]
  have hgb : g ⬝ᵥ b = 1 := by
    rw [hbdef, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hgu]
  have hhc : h ⬝ᵥ c = 1 := by
    rw [hcdef, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hhv]
  have hb0 : b ≠ 0 := by
    rintro hb0
    rw [hb0, dotProduct_zero] at hgb
    exact zero_ne_one hgb
  have hc0 : c ≠ 0 := by
    rintro hc0
    rw [hc0, dotProduct_zero] at hhc
    exact zero_ne_one hhc
  obtain ⟨lam, hlam0, hlam⟩ := cor34 M₀ M a hrank b c hb0 hc0 hb hc
  refine ⟨(b, c), ⟨hb, hc, ?_, ha1, hgb, hhc⟩, ?_⟩
  · intro i j hi hj
    have := hder i j hi hj
    rw [← hrep, hlam, hlam] at this
    exact mul_left_cancel₀ hlam0 this
  · rintro ⟨b', c'⟩ ⟨hb', hc', -, -, hgb', hhc'⟩
    exact Prod.ext (uniq_left _ hrank g b b' hb0 hb hb' hgb hgb')
      (uniq_right _ hrank h c c' hc0 hc hc' hhc hhc')

end P2M_9425b25e

theorem solution {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (hn : 2 ≤ n)
    (hrep : affineMatrixPolynomial m M₀ M = powerSum n)
    (g h : Fin m → ℂ) (hgh : NormalizesKernels M₀ M g h)
    {a : Fin n → ℂ} (ha : a ∈ polarSlice n) :
    ∃! p : (Fin m → ℂ) × (Fin m → ℂ), (a, p.1, p.2) ∈ proxySystem M₀ M g h :=
  P2M_9425b25e.main M₀ M hn hrep g h hgh ha

