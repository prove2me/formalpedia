-- Prove2me | solution 1 for PerfCompQPS.k_props
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-16T09:33:13.80716+00:00
-- url     : https://prove2.me/submissions/0ad7cad1-bbb7-4614-a6d8-01252360f22a

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_15.hex_b1.Def_PerfCompQPS_KMatrix
import Theorems.hex_a1.hex_f8.Thm_PerfCompQPS_eq_5_1
import Theorems.hex_ae.hex_4c.Thm_PerfCompQPS_eq_5_2

section
namespace QIP2027

/-- The norm estimate in Liu–Vidick v3, Eq. (5.6), after the two spectral
bounds have been proved. In its application, (u=A v) with
(A=(I-M)^d), and (w=B v) with (B=(I-M^2)^d|z\rangle\langle z|). -/
theorem kMatrix_soundness_estimate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u w v : E) (α β : ℝ)
    (hα : 1 / 4 ≤ α) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (hu : (1 / 2 : ℝ) * ‖v‖ ≤ ‖u‖) (hw : ‖w‖ ≤ ‖v‖) :
    (1 / 16 : ℝ) * ‖v‖ ≤ ‖α • u - (α * β) • w‖ := by
  have ha0 : 0 ≤ α := by linarith
  have hab0 : 0 ≤ α * β := mul_nonneg ha0 hβ0
  have hquarter : (1 / 4 : ℝ) * ‖v‖ ≤ ‖u‖ - β * ‖w‖ := by
    have hw' : β * ‖w‖ ≤ (1 / 4 : ℝ) * ‖v‖ :=
      (mul_le_mul_of_nonneg_left hw hβ0).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg v))
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hquarter ha0
  have hscaleA := mul_le_mul_of_nonneg_right hα (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (norm_nonneg v))
  have hlow : (1 / 16 : ℝ) * ‖v‖ ≤ α * ‖u‖ - (α * β) * ‖w‖ := by
    nlinarith only [hscaled, hscaleA]
  have htri := norm_add_le (α • u - (α * β) • w) ((α * β) • w)
  rw [sub_add_cancel, norm_smul_of_nonneg ha0, norm_smul_of_nonneg hab0] at htri
  linarith only [hlow, htri]

end QIP2027
end

section
set_option autoImplicit false

open Matrix WithLp Complex
open scoped Matrix.Norms.L2Operator

namespace QIP2027

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unitary changes of coordinates preserve the Euclidean norm of a column vector. -/
theorem unitary_mulVec_norm_eq (U : Matrix.unitaryGroup n ℂ) (v : n → ℂ) :
    ‖toLp (2 : ENNReal) ((U : Matrix n n ℂ) *ᵥ v)‖ = ‖toLp (2 : ENNReal) v‖ := by
  have hu : ((U : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp]
  congr 1
  rw [dotProduct_comm ((U : Matrix n n ℂ) *ᵥ v), Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, dotProduct_comm]

/-- Diagonal matrices act on each Euclidean coordinate independently. -/
theorem diagonal_mulVec_norm_bounds (D : n → ℂ) (v : n → ℂ)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h : ∀ i, lo ≤ ‖D i‖ ∧ ‖D i‖ ≤ hi) :
    lo * ‖toLp (2 : ENNReal) v‖ ≤ ‖toLp (2 : ENNReal) (diagonal D *ᵥ v)‖ ∧
      ‖toLp (2 : ENNReal) (diagonal D *ᵥ v)‖ ≤ hi * ‖toLp (2 : ENNReal) v‖ := by
  constructor
  · refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, EuclideanSpace.norm_sq_eq, Matrix.mulVec_diagonal,
      norm_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo (h i).1 2) (sq_nonneg _)
  · refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, EuclideanSpace.norm_sq_eq, Matrix.mulVec_diagonal,
      norm_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i).2 2) (sq_nonneg _)

/-- Scalar bounds in the soundness branch when each acceptance eigenvalue is at most 1/(2d). -/
theorem soundness_eigenvalue_bounds (d : ℕ) (hd : 0 < d) (x : ℝ)
    (hx : 0 ≤ x) (hxd : x ≤ 1 / (2 * (d : ℝ))) :
    (1 / 2 : ℝ) ≤ (1 - x) ^ d ∧ 0 ≤ (1 - x ^ 2) ^ d ∧ (1 - x ^ 2) ^ d ≤ 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hhalf : x ≤ 1 / 2 := by
    apply hxd.trans
    gcongr
    linarith
  have hdx : (d : ℝ) * x ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mp hxd
    nlinarith only [h]
  have hBern : 1 + (d : ℝ) * (-x) ≤ (1 + (-x)) ^ d :=
    one_add_mul_le_pow (by linarith) d
  constructor
  · rw [← sub_eq_add_neg] at hBern
    nlinarith only [hBern, hdx]
  · have hb0 : 0 ≤ 1 - x ^ 2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hhalf)]
    have hb1 : 1 - x ^ 2 ≤ 1 := by nlinarith
    exact ⟨pow_nonneg hb0 d, pow_le_one₀ hb0 hb1⟩


/-- The diagonal Euclidean bounds survive unitary conjugation. -/
theorem unitary_diagonal_mulVec_norm_bounds (U : Matrix.unitaryGroup n ℂ)
    (D : n → ℂ) (v : n → ℂ) (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h : ∀ i, lo ≤ ‖D i‖ ∧ ‖D i‖ ≤ hi) :
    lo * ‖toLp (2 : ENNReal) v‖ ≤
        ‖toLp (2 : ENNReal) (Unitary.conjStarAlgAut ℂ _ U (diagonal D) *ᵥ v)‖ ∧
      ‖toLp (2 : ENNReal) (Unitary.conjStarAlgAut ℂ _ U (diagonal D) *ᵥ v)‖ ≤
        hi * ‖toLp (2 : ENNReal) v‖ := by
  rw [Unitary.conjStarAlgAut_apply]
  simp only [← Matrix.mulVec_mulVec, unitary_mulVec_norm_eq U]
  have hV := unitary_mulVec_norm_eq (star U) v
  have hb := diagonal_mulVec_norm_bounds D ((star (U : Matrix n n ℂ)) *ᵥ v)
    lo hi hlo hhi h
  rw [Unitary.coe_star] at hV
  rwa [hV] at hb

/-- A rank-one coordinate projection deletes all but one coordinate. -/
theorem coordProj_mulVec (z : n) (v : n → ℂ) :
    ((Matrix.of fun i j : n ↦ if i = z ∧ j = z then (1 : ℂ) else 0) *ᵥ v) =
      Pi.single z (v z) := by
  ext i
  by_cases hi : i = z
  · subst i
    simp [Matrix.mulVec, dotProduct, Finset.sum_ite_eq']
  · simp [Matrix.mulVec, dotProduct, hi]

theorem coordProj_mulVec_norm_le (z : n) (v : n → ℂ) :
    ‖toLp (2 : ENNReal)
      ((Matrix.of fun i j : n ↦ if i = z ∧ j = z then (1 : ℂ) else 0) *ᵥ v)‖ ≤
        ‖toLp (2 : ENNReal) v‖ := by
  rw [coordProj_mulVec]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ by
    change ‖(Pi.single z (v z) : n → ℂ) i‖ ^ 2 ≤ ‖v i‖ ^ 2
    by_cases hi : i = z
    · subst i; simp
    · simp [hi]

/-- At the exact reciprocal of the selected diagonal entry, the rank-one factor kills
the corresponding matrix column. This is the algebraic step in Liu–Vidick §5.3. -/
theorem rankOneFactor_kills_col (B : Matrix n n ℂ) (β : ℂ) (z : n)
    (hβ : β * B z z = 1) :
    let v := B *ᵥ Pi.single z (1 : ℂ)
    v ≠ 0 ∧
      ((1 : Matrix n n ℂ) -
          β • (B * Matrix.of (fun i j : n ↦ if i = z ∧ j = z then (1 : ℂ) else 0))) *ᵥ v = 0 := by
  dsimp
  have hz : (B *ᵥ Pi.single z (1 : ℂ)) z = B z z := by simp
  have hB : B z z ≠ 0 := by intro h; simp [h] at hβ
  refine ⟨?_, ?_⟩
  · intro h
    apply hB
    simpa [hz] using congr_fun h z
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      coordProj_mulVec, hz]
    ext i
    simp [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hβ, one_mul, sub_self]


/-- The two operator estimates in the soundness argument, before applying the
coefficient bounds and reverse triangle inequality. -/
theorem soundness_power_bounds (M : Matrix n n ℂ) (hM : M.IsHermitian) (d : ℕ) (hd : 0 < d)
    (h : ∀ i, 0 ≤ hM.eigenvalues i ∧ hM.eigenvalues i ≤ 1 / (2 * (d : ℝ)))
    (v : n → ℂ) :
    (1 / 2 : ℝ) * ‖toLp (2 : ENNReal) v‖ ≤ ‖toLp (2 : ENNReal) (((1-M)^d) *ᵥ v)‖ ∧
      ‖toLp (2 : ENNReal) (((1-M^2)^d) *ᵥ v)‖ ≤ ‖toLp (2 : ENNReal) v‖ := by
  let U := hM.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let x : n → ℂ := fun i ↦ (hM.eigenvalues i : ℂ)
  have hx : M = E (diagonal x) := hM.spectral_theorem
  let F := E.toRingHom.comp (Matrix.diagonalRingHom n ℂ)
  have hF : F x = M := hx.symm
  have hA : ((1-M)^d) = E (diagonal ((1-x)^d)) := by
    change (1-M)^d = F ((1-x)^d)
    rw [map_pow, map_sub, map_one, hF]
  have hB : ((1-M^2)^d) = E (diagonal ((1-x^2)^d)) := by
    change (1-M^2)^d = F ((1-x^2)^d)
    rw [map_pow, map_sub, map_one, map_pow, hF]
  constructor
  · rw [hA]
    refine (unitary_diagonal_mulVec_norm_bounds U _ v (1/2) 1 (by norm_num) (by norm_num)
      fun i ↦ ?_).1
    have hh := soundness_eigenvalue_bounds d hd _ (h i).1 (h i).2
    have hlow : (0 : ℝ) ≤ (1-hM.eigenvalues i)^d := by linarith [hh.1]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hhalf : hM.eigenvalues i ≤ 1 / 2 := by
      apply (h i).2.trans
      gcongr
      linarith
    have hu : (1-hM.eigenvalues i)^d ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith [(h i).1])
    change (1 / 2 : ℝ) ≤ ‖(1 - (hM.eigenvalues i : ℂ)) ^ d‖ ∧
      ‖(1 - (hM.eigenvalues i : ℂ)) ^ d‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      Complex.norm_real, Real.norm_of_nonneg hlow]
    exact ⟨hh.1, hu⟩
  · rw [hB, ← one_mul ‖toLp (2 : ENNReal) v‖]
    refine (unitary_diagonal_mulVec_norm_bounds U _ v 0 1 (by norm_num) (by norm_num)
      fun i ↦ ?_).2
    have hh := soundness_eigenvalue_bounds d hd _ (h i).1 (h i).2
    change (0 : ℝ) ≤ ‖(1 - (hM.eigenvalues i : ℂ) ^ 2) ^ d‖ ∧
      ‖(1 - (hM.eigenvalues i : ℂ) ^ 2) ^ d‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg hh.2.1]
    exact hh.2


/-- The matrix from Liu–Vidick §5.1, matching the displayed Prove2Me definition. -/
noncomputable def paperK (M : Matrix n n ℂ) (d : ℕ) (α β : ℝ) (z : n) : Matrix n n ℂ :=
  (α : ℂ) • ((1 - M) ^ d *
    (1 - (β : ℂ) • ((1 + M) ^ d * Matrix.of fun i j => if i = z ∧ j = z then (1 : ℂ) else 0)))

/-- The alternate expression (5.3), requiring no Hermiticity assumption. -/
theorem paperK_eq_sub (M : Matrix n n ℂ) (d : ℕ) (α β : ℝ) (z : n) :
    paperK M d α β z =
      (α : ℂ) • (1 - M)^d - ((α * β : ℝ) : ℂ) •
        ((1 - M^2)^d * Matrix.of fun i j => if i = z ∧ j = z then (1 : ℂ) else 0) := by
  have hc : Commute (1 - M) (1 + M) :=
    (Commute.one_left (1 + M)).sub_left
      ((Commute.one_right M).add_right (Commute.refl M))
  have hprod : (1 - M) * (1 + M) = 1 - M^2 := by
    simp [Matrix.sub_mul, Matrix.mul_add, pow_two]
  unfold paperK
  rw [Matrix.mul_sub, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, ← hc.mul_pow,
    hprod, smul_sub, smul_smul, Complex.ofReal_mul]

/-- The soundness inequality for a Hermitian acceptance matrix and valid coefficients.
The hypotheses on the spectrum are separated from the verifier encoding. -/
theorem paperK_soundness_of_eigenvalue_bounds
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (d : ℕ) (hd : 0 < d)
    (h : ∀ i, 0 ≤ hM.eigenvalues i ∧ hM.eigenvalues i ≤ 1 / (2 * (d : ℝ)))
    (α β : ℝ) (hα : 1 / 4 ≤ α) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (z : n) (v : n → ℂ) :
    (1 / 256 : ℝ) * (∑ i, ‖v i‖ ^ 2) ≤ ∑ i, ‖(paperK M d α β z *ᵥ v) i‖ ^ 2 := by
  let P : Matrix n n ℂ := Matrix.of fun i j => if i = z ∧ j = z then (1 : ℂ) else 0
  have hu := (soundness_power_bounds M hM d hd h v).1
  have hw := (soundness_power_bounds M hM d hd h (P *ᵥ v)).2.trans
    (coordProj_mulVec_norm_le z v)
  have hnorm := kMatrix_soundness_estimate
    (toLp (2 : ENNReal) (((1 - M)^d) *ᵥ v))
    (toLp (2 : ENNReal) (((1 - M^2)^d) *ᵥ (P *ᵥ v)))
    (toLp (2 : ENNReal) v) α β hα hβ0 hβ hu hw
  have hK : toLp (2 : ENNReal) (paperK M d α β z *ᵥ v) =
      α • toLp (2 : ENNReal) (((1 - M)^d) *ᵥ v) -
        (α * β) • toLp (2 : ENNReal) (((1 - M^2)^d) *ᵥ (P *ᵥ v)) := by
    rw [paperK_eq_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_smul, ← Matrix.mulVec_mulVec]
    rfl
  rw [← hK] at hnorm
  have hsq := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hnorm
  simp only [mul_pow, EuclideanSpace.norm_sq_eq] at hsq
  norm_num at hsq
  exact hsq


/-- The exact nonzero kernel vector once the honest label has passed the checks. -/
theorem paperK_has_kernel_of_label (M : Matrix n n ℂ) (d : ℕ) (α β : ℝ) (z : n)
    (hβ : (β : ℂ) * ((1 + M)^d) z z = 1) :
    ∃ v : n → ℂ, v ≠ 0 ∧ paperK M d α β z *ᵥ v = 0 := by
  let B : Matrix n n ℂ := (1 + M)^d
  obtain ⟨hv, hk⟩ := rankOneFactor_kills_col B (β : ℂ) z hβ
  refine ⟨B *ᵥ Pi.single z (1 : ℂ), hv, ?_⟩
  unfold paperK
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  rw [hk, Matrix.mulVec_zero, smul_zero]

/-- The trace of the positive power in Liu–Vidick (5.5), computed in the original
eigenbasis so no compatibility between two choices of eigenvectors is needed. -/
theorem trace_one_add_pow_re (M : Matrix n n ℂ) (hM : M.IsHermitian) (d : ℕ) :
    (Matrix.trace ((1 + M) ^ d)).re = ∑ i, (1 + hM.eigenvalues i) ^ d := by
  let U := hM.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let x : n → ℂ := fun i ↦ (hM.eigenvalues i : ℂ)
  let F := E.toRingHom.comp (Matrix.diagonalRingHom n ℂ)
  have hF : F x = M := hM.spectral_theorem.symm
  have hB : (1 + M) ^ d = E (diagonal ((1 + x) ^ d)) := by
    change (1 + M) ^ d = F ((1 + x) ^ d)
    rw [map_pow, map_add, map_one, hF]
  rw [hB, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((1 + (hM.eigenvalues i : ℂ)) ^ d).re = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A large acceptance eigenvalue forces a diagonal entry at least six when the
matrix is indexed by the computational basis of a witness of width `w`. -/
theorem exists_large_diagonal_of_eigenvalue (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (w : ℕ) (hcard : Fintype.card n = 2 ^ w)
    (hnonneg : ∀ i, 0 ≤ hM.eigenvalues i) (i : n)
    (hi : 1 - 1 / (2 * ((w + 3 : ℕ) : ℝ)) ≤ hM.eigenvalues i) :
    ∃ z, (6 : ℝ) ≤ (((1 + M) ^ (w + 3)) z z).re := by
  let d := w + 3
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
  let a : ℝ := -(1 / (4 * (d : ℝ)))
  have hfour : (0 : ℝ) < 4 * (d : ℝ) := by positivity
  have ha0 : -2 ≤ a := by
    unfold a
    have h' : (1 : ℝ) / (4 * (d : ℝ)) ≤ 2 :=
      (div_le_iff₀ hfour).2 (by linarith)
    linarith
  have heq : (1 : ℝ) + (d : ℝ) * a = 3 / 4 := by
    dsimp [a]
    field_simp
    ring
  have hBern : (3 / 4 : ℝ) ≤ (1 + a) ^ d := by
    rw [← heq]
    exact one_add_mul_le_pow ha0 d
  have hbase : 2 * (1 + a) ≤ 1 + hM.eigenvalues i := by
    dsimp [a]
    change 1 - 1 / (2 * (d : ℝ)) ≤ hM.eigenvalues i at hi
    have hfrac : (2 : ℝ) * (1 / (4 * (d : ℝ))) = 1 / (2 * (d : ℝ)) := by
      field_simp
      ring
    linarith only [hi, hfrac]
  have ha1 : 0 ≤ 1 + a := by
    unfold a
    have h' : (1 : ℝ) / (4 * (d : ℝ)) ≤ 1 :=
      (div_le_iff₀ hfour).2 (by linarith)
    linarith
  have hbound : (6 : ℝ) * (2 : ℝ) ^ w ≤ (1 + hM.eigenvalues i) ^ d := by
    calc
      (6 : ℝ) * (2 : ℝ) ^ w = 2 ^ d * (3 / 4) := by
        dsimp [d]
        rw [pow_add]
        ring
      _ ≤ 2 ^ d * (1 + a) ^ d := mul_le_mul_of_nonneg_left hBern (by positivity)
      _ = (2 * (1 + a)) ^ d := (mul_pow _ _ _).symm
      _ ≤ (1 + hM.eigenvalues i) ^ d := pow_le_pow_left₀ (by positivity) hbase d
  have hsum : (6 : ℝ) * (2 : ℝ) ^ w ≤ ∑ j, (1 + hM.eigenvalues j) ^ d :=
    by
      apply hbound.trans
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      intro j _
      exact pow_nonneg (by linarith [hnonneg j]) _
  have hall : ∑ _ : n, (6 : ℝ) ≤ ∑ j : n, (((1 + M) ^ d) j j).re := by
    rw [← Complex.re_sum]
    change ∑ _ : n, (6 : ℝ) ≤ (Matrix.trace ((1 + M) ^ d)).re
    rw [trace_one_add_pow_re M hM d]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_pow,
      Nat.cast_ofNat]
    simpa only [mul_comm] using hsum
  obtain ⟨z, _, hz⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    ⟨i, Finset.mem_univ i⟩ hall
  exact ⟨z, hz⟩

/-- Turn the exact precision equation (5.1) at a chosen basis entry into the
natural-number range and reciprocal identity required by `PerfCompQPS.k_props`. -/
theorem honest_label_of_scaled_diagonal (h d : ℕ) (b : ℂ) (hb : 4 ≤ b.re)
    (e : ∃ N : ℤ, 1 ≤ N ∧ N ≤ 2 ^ ((h + 1) * d) ∧ (2 : ℂ) ^ (h * d) * b = N) :
    ∃ m : ℕ, 2 ^ (h * d + 2) ≤ m ∧ m < 2 ^ ((h + 1) * d + 1) ∧
      (((2 : ℝ) ^ (h * d) / (m : ℝ) : ℝ) : ℂ) * b = 1 := by
  obtain ⟨N, hNpos, hNup, he⟩ := e
  let m := N.toNat
  have hm : (m : ℤ) = N := Int.toNat_of_nonneg (by omega)
  have hm0 : 0 < m := by omega
  have he' : (2 : ℂ) ^ (h * d) * b = (m : ℂ) := by exact_mod_cast he.trans (by rw [← hm]; simp)
  have hlre := congrArg Complex.re he'
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.mul_re] at hlre
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re] at hlre
  have hmlo : 2 ^ (h * d + 2) ≤ m := by
    have hh : (2 : ℝ) ^ (h * d + 2) ≤ (m : ℝ) := by
      rw [pow_add, ← hlre]
      exact mul_le_mul_of_nonneg_left (by norm_num; exact hb) (by positivity)
    exact_mod_cast hh
  have hmup : m ≤ 2 ^ ((h + 1) * d) := by
    rw [← hm] at hNup
    exact_mod_cast hNup
  refine ⟨m, hmlo, hmup.trans_lt ?_, ?_⟩
  · rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ ((h + 1) * d) := by positivity
    omega
  · have hc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    rw [div_mul_eq_mul_div, he', div_self hc]

/-- Assembly of the matrix-level yes case, using the integrality hypothesis
from Eq. (5.1) at the very entry selected by the spectral argument. -/
theorem paperK_completeness_of_eigenvalue
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (h w : ℕ)
    (hcard : Fintype.card n = 2 ^ w)
    (hnonneg : ∀ i, 0 ≤ hM.eigenvalues i)
    (hlarge : ∃ i, 1 - 1 / (2 * ((w + 3 : ℕ) : ℝ)) ≤ hM.eigenvalues i)
    (prec : ∀ z : n, ∃ N : ℤ, 1 ≤ N ∧ N ≤ 2 ^ ((h + 1) * (w + 3)) ∧
      (2 : ℂ) ^ (h * (w + 3)) * ((1 + M) ^ (w + 3)) z z = N)
    (α : ℕ → ℝ) :
    ∃ (z : n) (m : ℕ), 2 ^ (h * (w + 3) + 2) ≤ m ∧ m < 2 ^ ((h + 1) * (w + 3) + 1) ∧
      ∃ v : n → ℂ, v ≠ 0 ∧
        paperK M (w + 3) (α m) ((2 : ℝ) ^ (h * (w + 3)) / (m : ℝ)) z *ᵥ v = 0 := by
  obtain ⟨i, hi⟩ := hlarge
  obtain ⟨z, hz⟩ := exists_large_diagonal_of_eigenvalue M hM w hcard hnonneg i hi
  obtain ⟨m, hlo, hup, hβ⟩ := honest_label_of_scaled_diagonal h (w + 3) _
    ((by norm_num : (4 : ℝ) ≤ 6).trans hz) (prec z)
  exact ⟨z, m, hlo, hup, paperK_has_kernel_of_label M (w + 3) _ _ z hβ⟩

end QIP2027
end

section
set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace QIP2027

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace pairing with a density matrix is a probability-weighted
average of the eigenvalues. No choice of basis for the density matrix is needed. -/
theorem spectral_trace_weights (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∃ p : n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (M * ρ).trace.re = ∑ i, hM.eigenvalues i * p i := by
  let U := hM.eigenvectorUnitary
  let W : Matrix n n ℂ := U
  let ρ' := Wᴴ * ρ * W
  have hw : W * Wᴴ = 1 := Unitary.coe_mul_star_self U
  have hρ' : ρ'.PosSemidef := hρ.conjTranspose_mul_mul_same W
  have htrace : ρ'.trace = 1 := by
    dsimp [ρ']
    rw [Matrix.trace_mul_cycle, hw, one_mul, htr]
  refine ⟨fun i ↦ (ρ' i i).re, fun i ↦ ?_, ?_, ?_⟩
  · exact (Complex.le_def.mp (hρ'.diag_nonneg (i := i))).1
  · simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re htrace
  · let D := Matrix.diagonal fun i ↦ (hM.eigenvalues i : ℂ)
    have hspec : M = W * D * Wᴴ := by
      have hs := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      exact hs
    have heq : (M * ρ).trace = (D * ρ').trace := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc (W * D) Wᴴ ρ, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    rw [heq]
    simp [Matrix.trace, Complex.re_sum, D, Matrix.diagonal_mul, Complex.mul_re]

/-- A high-accepting density matrix guarantees a large eigenvalue. -/
theorem exists_eigenvalue_ge_of_trace_ge (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (a : ℝ)
    (ha : a ≤ (M * ρ).trace.re) : ∃ i, a ≤ hM.eigenvalues i := by
  obtain ⟨p,hp,hpsum,hv⟩ := spectral_trace_weights M hM ρ hρ htr
  let s := Finset.univ.filter fun i ↦ 0 < p i
  have hzero (i : n) (hi : i ∉ s) : p i = 0 := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hp i)
  have hpsum' : ∑ i ∈ s, p i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ hzero i hi), hpsum]
  have hs : s.Nonempty := by
    by_contra! hh
    simp [hh] at hpsum'
  by_contra! hh
  have hstrict : ∑ i ∈ s, hM.eigenvalues i * p i < ∑ i ∈ s, a * p i := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro i hi
    exact mul_lt_mul_of_pos_right (hh i) (Finset.mem_filter.mp hi).2
  rw [← Finset.mul_sum, hpsum', mul_one] at hstrict
  rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by rw [hzero i hi, mul_zero])] at hstrict
  exact (not_lt_of_ge ha) (hv ▸ hstrict)

/-- Soundness against every density matrix implies the same eigenvalue bound. -/
theorem eigenvalues_le_of_trace_le (M : Matrix n n ℂ) (hM : M.IsHermitian) (a : ℝ)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → (M * ρ).trace.re ≤ a)
    (i : n) : hM.eigenvalues i ≤ a := by
  let v := hM.eigenvectorBasis i
  let x : n → ℂ := v
  let ρ := vecMulVec x (star x)
  have hp : ρ.PosSemidef := posSemidef_vecMulVec_self_star x
  have ht : ρ.trace = 1 := by
    rw [show ρ = vecMulVec x (star x) by rfl, Matrix.trace_vecMulVec,
      ← EuclideanSpace.inner_eq_star_dotProduct v v, inner_self_eq_norm_sq_to_K,
      hM.eigenvectorBasis.orthonormal.1 i]
    simp
  have hE : (M * ρ).trace.re = hM.eigenvalues i := by
    rw [show ρ = vecMulVec x (star x) by rfl, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm]
    exact (hM.eigenvalues_eq i).symm
  simpa only [hE] using h ρ hp ht

end QIP2027
end

section
set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QIP2027

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix form of Liu–Vidick's two guarantees for K, from promises expressed
directly as acceptance probabilities and the exact arithmetic of Eq. (5.1)-(5.2). -/
theorem paperK_properties_of_density_promises
    (M : Matrix n n ℂ) (hM : M.PosSemidef) (h w : ℕ)
    (hcard : Fintype.card n = 2 ^ w)
    (prec : ∀ z : n, ∃ N : ℤ, 1 ≤ N ∧ N ≤ 2 ^ ((h + 1) * (w + 3)) ∧
      (2 : ℂ) ^ (h * (w + 3)) * ((1 + M) ^ (w + 3)) z z = N)
    (α : ℕ → ℝ)
    (coeff : ∀ m : ℕ, 2 ^ (h * (w + 3) + 2) ≤ m →
      m < 2 ^ ((h + 1) * (w + 3) + 1) →
        (1 / 4 : ℝ) ≤ α m ∧
        (0 : ℝ) ≤ 2 ^ (h * (w + 3)) / (m : ℝ) ∧
        (2 : ℝ) ^ (h * (w + 3)) / (m : ℝ) ≤ 1 / 4) :
    ((∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
        1 - 1 / (2 * ((w + 3 : ℕ) : ℝ)) ≤ (M * ρ).trace.re) →
      ∃ (z : n) (m : ℕ), 2 ^ (h * (w + 3) + 2) ≤ m ∧
        m < 2 ^ ((h + 1) * (w + 3) + 1) ∧
        ∃ v : n → ℂ, v ≠ 0 ∧
          paperK M (w + 3) (α m) ((2 : ℝ) ^ (h * (w + 3)) / (m : ℝ)) z *ᵥ v = 0) ∧
    ((∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
        (M * ρ).trace.re ≤ 1 / (2 * ((w + 3 : ℕ) : ℝ))) →
      ∀ (z : n) (m : ℕ), 2 ^ (h * (w + 3) + 2) ≤ m →
        m < 2 ^ ((h + 1) * (w + 3) + 1) → ∀ v : n → ℂ,
        (1 / 256 : ℝ) * ∑ i, ‖v i‖ ^ 2 ≤
          ∑ i, ‖(paperK M (w + 3) (α m)
            ((2 : ℝ) ^ (h * (w + 3)) / (m : ℝ)) z *ᵥ v) i‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ, hρ, htr, ha⟩
    exact paperK_completeness_of_eigenvalue M hM.isHermitian h w hcard
      hM.eigenvalues_nonneg
      (exists_eigenvalue_ge_of_trace_ge M hM.isHermitian ρ hρ htr _ ha) prec α
  · intro hs z m hlo hhi v
    obtain ⟨hα, hβ₀, hβ₁⟩ := coeff m hlo hhi
    exact paperK_soundness_of_eigenvalue_bounds M hM.isHermitian (w + 3) (by omega)
      (fun i ↦ ⟨hM.eigenvalues_nonneg i, eigenvalues_le_of_trace_le M hM.isHermitian _ hs i⟩)
      _ _ hα hβ₀ hβ₁ z v

end QIP2027
end

section
open Matrix
open scoped ComplexOrder

open PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Section 5.1 (pp. 18-19), the properties of `K` with `d := w + 3`. Yes: if `‖M‖ ≥ 1 − 1/(2d)`, some
valid label `(z, m)` gives `ker K ≠ {0}`. No: if `M ⪯ I/(2d)`, every valid label gives
`σ_min(K) ≥ 1/16`, that is `‖Kv‖² ≥ ‖v‖²/256` for every vector `v`. -/
theorem solution (V : Verifier Gq) :
    (V.AcceptsSomeProof (1 - 1 / (2 * ((V.proofQubits + 3 : ℕ) : ℝ))) →
      ∃ (z : V.Proof) (m : ℕ),
        2 ^ (hadamardCount V.gates * (V.proofQubits + 3) + 2) ≤ m ∧
        m < 2 ^ ((hadamardCount V.gates + 1) * (V.proofQubits + 3) + 1) ∧
        ∃ v : V.Proof → ℂ, v ≠ 0 ∧
          Kmat V.acceptanceOperator (V.proofQubits + 3) (alphaOf m)
            (betaOf (hadamardCount V.gates) (V.proofQubits + 3) m) z *ᵥ v = 0) ∧
    (V.AcceptsAllProofsAtMost (1 / (2 * ((V.proofQubits + 3 : ℕ) : ℝ))) →
      ∀ (z : V.Proof) (m : ℕ),
        2 ^ (hadamardCount V.gates * (V.proofQubits + 3) + 2) ≤ m →
        m < 2 ^ ((hadamardCount V.gates + 1) * (V.proofQubits + 3) + 1) →
        ∀ v : V.Proof → ℂ,
          (1 / 256 : ℝ) * ∑ i, ‖v i‖ ^ 2 ≤
            ∑ i, ‖(Kmat V.acceptanceOperator (V.proofQubits + 3) (alphaOf m)
              (betaOf (hadamardCount V.gates) (V.proofQubits + 3) m) z *ᵥ v) i‖ ^ 2) := by
  classical
  have hm : V.acceptanceOperator.PosSemidef := by
    have hp : V.acceptProjector.PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro w
      change (0 : ℂ) ≤ if w V.output then 1 else 0
      split <;> simp
    simpa only [Verifier.acceptanceOperator, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      hp.conjTranspose_mul_mul_same (V.unitary * V.ancillaZero)
  have hc : Fintype.card V.Proof = 2 ^ V.proofQubits := by
    simp [Verifier.Proof, Basis]
  have h :=
    QIP2027.paperK_properties_of_density_promises V.acceptanceOperator hm
      (hadamardCount V.gates) V.proofQubits hc
      (fun z => PerfCompQPS.eq_5_1 V (V.proofQubits + 3) z) alphaOf
      (fun m hlo hhi => by
        obtain ⟨_, _, _, _, _, ha, _, hb, hbb, _, _, _⟩ :=
          PerfCompQPS.eq_5_2 (hadamardCount V.gates) (V.proofQubits + 3) m hlo hhi
        exact ⟨ha, hb.le, hbb⟩)
  constructor
  · intro hy
    apply h.1
    obtain ⟨ρ, ⟨hp, ht⟩, ha⟩ := hy
    exact ⟨ρ, hp, ht, ha⟩
  · intro hn
    exact h.2 (fun ρ hp ht => hn ρ ⟨hp, ht⟩)
end
