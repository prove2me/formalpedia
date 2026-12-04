-- Prove2me | solution 1 for BirkhoffGlobalSection.critical_estimate_hessian_pos
-- status  : ACCEPTED   (disprove)
-- author  : @arleee
-- created : 2026-12-04T05:04:48.947287+00:00
-- url     : https://prove2.me/submissions/f9096e26-d010-4959-b6ef-e1fcf05ab52e

import Definitions.hex_6f.hex_da.Def_BirkhoffGlobalSection_RegularizationModel
import Definitions.hex_03.hex_64.Def_BirkhoffGlobalSection_EHCriticalConvexity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open BirkhoffGlobalSection Real

noncomputable section

namespace EHHessianCounterexample

/-! ### Explicit first and second derivatives of the one-variable pieces -/

def F1d (u : ℝ) : ℝ := cos (2 * u) * 2 / 8
def F1dd (u : ℝ) : ℝ := -(sin (2 * u) * 2) * 2 / 8
def F2d (u : ℝ) : ℝ := cosh (2 * u) * 2 / 8
def F2dd (u : ℝ) : ℝ := sinh (2 * u) * 2 * 2 / 8
def W1d (u : ℝ) : ℝ :=
  cosh u * sinh u - sinh u / 2 - sinh (2 * u) * cosh (2 * u) / 32
def W1dd (u : ℝ) : ℝ :=
  sinh u * sinh u + cosh u * cosh u - cosh u / 2
    - (cosh (2 * u) * 2 * cosh (2 * u) + sinh (2 * u) * (sinh (2 * u) * 2)) / 32
def W2d (u : ℝ) : ℝ := cos u * sin u - sin (2 * u) * cos (2 * u) / 32
def W2dd (u : ℝ) : ℝ :=
  cos u * cos u - sin u * sin u
    - (cos (2 * u) * 2 * cos (2 * u) - sin (2 * u) * (sin (2 * u) * 2)) / 32

lemma hd2 (u : ℝ) : HasDerivAt (fun u : ℝ => 2 * u) 2 u := by
  simpa using (hasDerivAt_id u).const_mul (2 : ℝ)

lemma hF1 (u : ℝ) : HasDerivAt ehF1 (F1d u) u :=
  ((hd2 u).sin.div_const 8).congr_deriv (by unfold F1d; ring)

lemma hF1d (u : ℝ) : HasDerivAt F1d (F1dd u) u :=
  (((hd2 u).cos.mul_const 2).div_const 8).congr_deriv (by unfold F1dd; ring)

lemma hF2 (u : ℝ) : HasDerivAt ehF2 (F2d u) u :=
  ((hd2 u).sinh.div_const 8).congr_deriv (by unfold F2d; ring)

lemma hF2d (u : ℝ) : HasDerivAt F2d (F2dd u) u :=
  (((hd2 u).cosh.mul_const 2).div_const 8).congr_deriv (by unfold F2dd; ring)

lemma hW1 (u : ℝ) : HasDerivAt ehW1 (W1d u) u :=
  ((((hasDerivAt_cosh u).fun_pow 2).div_const 2).fun_sub ((hasDerivAt_cosh u).div_const 2)
    |>.fun_sub (((hd2 u).sinh.fun_pow 2).div_const 128)).congr_deriv
    (by unfold W1d; push_cast; ring)

lemma hW1d (u : ℝ) : HasDerivAt W1d (W1dd u) u :=
  (((hasDerivAt_cosh u).fun_mul (hasDerivAt_sinh u)).fun_sub ((hasDerivAt_sinh u).div_const 2)
    |>.fun_sub (((hd2 u).sinh.fun_mul (hd2 u).cosh).div_const 32)).congr_deriv
    (by unfold W1dd; ring)

lemma hW2 (u : ℝ) : HasDerivAt ehW2 (W2d u) u :=
  ((((hasDerivAt_cos u).fun_pow 2).fun_neg.div_const 2).fun_sub
    (((hd2 u).sin.fun_pow 2).div_const 128)).congr_deriv (by unfold W2d; push_cast; ring)

lemma hW2d (u : ℝ) : HasDerivAt W2d (W2dd u) u :=
  (((hasDerivAt_cos u).fun_mul (hasDerivAt_sin u)).fun_sub
    (((hd2 u).sin.fun_mul (hd2 u).cos).div_const 32)).congr_deriv (by unfold W2dd; ring)

lemma dF1 : deriv ehF1 = F1d := funext fun u => (hF1 u).deriv
lemma ddF1 : deriv (deriv ehF1) = F1dd := by rw [dF1]; exact funext fun u => (hF1d u).deriv
lemma dF2 : deriv ehF2 = F2d := funext fun u => (hF2 u).deriv
lemma ddF2 : deriv (deriv ehF2) = F2dd := by rw [dF2]; exact funext fun u => (hF2d u).deriv
lemma dW1 : deriv ehW1 = W1d := funext fun u => (hW1 u).deriv
lemma ddW1 : deriv (deriv ehW1) = W1dd := by rw [dW1]; exact funext fun u => (hW1d u).deriv
lemma dW2 : deriv ehW2 = W2d := funext fun u => (hW2 u).deriv
lemma ddW2 : deriv (deriv ehW2) = W2dd := by rw [dW2]; exact funext fun u => (hW2d u).deriv

/-! ### Values on the line `x₂ = π/2` -/

lemma two_mul_pi_div_two : 2 * (π / 2) = π := by ring

lemma ehF1_pi2 : ehF1 (π / 2) = 0 := by simp [ehF1, two_mul_pi_div_two]
lemma F1d_pi2 : F1d (π / 2) = -1 / 4 := by
  simp [F1d, two_mul_pi_div_two]; norm_num
lemma F1dd_pi2 : F1dd (π / 2) = 0 := by simp [F1dd, two_mul_pi_div_two]
lemma ehW2_pi2 : ehW2 (π / 2) = 0 := by simp [ehW2, two_mul_pi_div_two]
lemma W2d_pi2 : W2d (π / 2) = 0 := by simp [W2d, two_mul_pi_div_two]
lemma W2dd_pi2 : W2dd (π / 2) = -17 / 16 := by
  simp [W2dd, two_mul_pi_div_two]; norm_num

/-! ### Values at `x₁ = log 64` -/

def x1 : ℝ := Real.log 64

lemma exp_x1 : exp x1 = 64 := exp_log (by norm_num)
lemma exp_neg_x1 : exp (-x1) = 1 / 64 := by rw [exp_neg, exp_x1]; norm_num
lemma exp_2x1 : exp (2 * x1) = 4096 := by
  rw [two_mul, exp_add, exp_x1]; norm_num
lemma exp_neg_2x1 : exp (-(2 * x1)) = 1 / 4096 := by rw [exp_neg, exp_2x1]; norm_num

lemma cosh_x1 : cosh x1 = (64 + 1 / 64) / 2 := by rw [cosh_eq, exp_x1, exp_neg_x1]
lemma sinh_x1 : sinh x1 = (64 - 1 / 64) / 2 := by rw [sinh_eq, exp_x1, exp_neg_x1]
lemma cosh_2x1 : cosh (2 * x1) = (4096 + 1 / 4096) / 2 := by
  rw [cosh_eq, exp_2x1, exp_neg_2x1]
lemma sinh_2x1 : sinh (2 * x1) = (4096 - 1 / 4096) / 2 := by
  rw [sinh_eq, exp_2x1, exp_neg_2x1]

lemma x1_pos : 0 < x1 := Real.log_pos (by norm_num)

lemma W1_x1 : ehW1 x1 = (((64 + 1 / 64) / 2) ^ 2 / 2 - (64 + 1 / 64) / 2 / 2
    - ((4096 - 1 / 4096) / 2) ^ 2 / 128 : ℝ) := by
  rw [ehW1, cosh_x1, sinh_2x1]

lemma W1d_x1 : W1d x1 = ((64 + 1 / 64) / 2 * ((64 - 1 / 64) / 2) - (64 - 1 / 64) / 2 / 2
    - (4096 - 1 / 4096) / 2 * ((4096 + 1 / 4096) / 2) / 32 : ℝ) := by
  rw [W1d, cosh_x1, sinh_x1, cosh_2x1, sinh_2x1]

lemma W1dd_x1 : W1dd x1 = ((64 - 1 / 64) / 2 * ((64 - 1 / 64) / 2)
    + (64 + 1 / 64) / 2 * ((64 + 1 / 64) / 2) - (64 + 1 / 64) / 2 / 2
    - ((4096 + 1 / 4096) / 2 * 2 * ((4096 + 1 / 4096) / 2)
      + (4096 - 1 / 4096) / 2 * ((4096 - 1 / 4096) / 2 * 2)) / 32 : ℝ) := by
  rw [W1dd, cosh_x1, sinh_x1, cosh_2x1, sinh_2x1]

lemma F2dd_x1 : F2dd x1 = ((4096 - 1 / 4096) / 2 * 2 * 2 / 8 : ℝ) := by
  rw [F2dd, sinh_2x1]

/-- The squared momentum radius at `(x1, π/2)`. -/
lemma R_val : ehR2 x1 (π / 2) = -2 * (((64 + 1 / 64) / 2) ^ 2 / 2 - (64 + 1 / 64) / 2 / 2
    - ((4096 - 1 / 4096) / 2) ^ 2 / 128 : ℝ) := by
  rw [ehR2, ehV, W1_x1, ehW2_pi2]; ring

/-! ### The point and the tangent vector -/

def ρ : ℝ := Real.sqrt (ehR2 x1 (π / 2))

def y0 : Phase := ![ρ, -ehF2 x1, x1, π / 2]

def v0 : Phase := ![1 / 4, 0, 0, 1]

lemma R_pos : 0 < ehR2 x1 (π / 2) := by rw [R_val]; norm_num

lemma ρ_sq : ρ ^ 2 = ehR2 x1 (π / 2) := Real.sq_sqrt R_pos.le
lemma ρ_pos : 0 < ρ := Real.sqrt_pos.mpr R_pos
lemma ρ_le : ρ ≤ 50811 / 200 := by
  rw [ρ, Real.sqrt_le_left (by norm_num), R_val]; norm_num

lemma H_diff : Differentiable ℝ ehCriticalHamiltonian := by
  unfold ehCriticalHamiltonian ehF1 ehF2 ehV ehW1 ehW2; fun_prop

/-- The directional derivative of `Ĥ` along `v0`, at every point. -/
def g (x : Phase) : ℝ := (x 0 + ehF1 (x 3)) * (1 / 4 + F1d (x 3)) + W2d (x 3)

lemma g_diff : Differentiable ℝ g := by
  unfold g ehF1 F1d W2d; fun_prop

lemma fderiv_H_v0 (x : Phase) : fderiv ℝ ehCriticalHamiltonian x v0 = g x := by
  rw [← (H_diff x).lineDeriv_eq_fderiv, lineDeriv]
  have hline : (fun t : ℝ => ehCriticalHamiltonian (x + t • v0)) = fun t =>
      ((x 0 + t * (1 / 4) + ehF1 (x 3 + t)) ^ 2 + (x 1 + ehF2 (x 2)) ^ 2) / 2
        + (ehW1 (x 2) + ehW2 (x 3 + t)) := by
    funext t; simp [ehCriticalHamiltonian, ehV, v0]
  rw [hline]
  have hs : HasDerivAt (fun t : ℝ => x 3 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 3)
  have hf1 : HasDerivAt (fun t : ℝ => ehF1 (x 3 + t)) (F1d (x 3)) 0 :=
    HasDerivAt.comp_const_add (x 3) 0 (by rw [add_zero]; exact hF1 (x 3))
  have hw2 : HasDerivAt (fun t : ℝ => ehW2 (x 3 + t)) (W2d (x 3)) 0 :=
    HasDerivAt.comp_const_add (x 3) 0 (by rw [add_zero]; exact hW2 (x 3))
  have hlin : HasDerivAt (fun t : ℝ => x 0 + t * (1 / 4)) (1 / 4) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 / 4 : ℝ)).const_add (x 0)
  have hA := (hlin.fun_add hf1).fun_pow 2
  have hall := (((hA.add_const ((x 1 + ehF2 (x 2)) ^ 2)).div_const 2).add
    (hw2.const_add (ehW1 (x 2))))
  refine hall.deriv.trans ?_
  simp [g]; ring

lemma fderiv_g_v0 : fderiv ℝ g y0 v0 = -17 / 16 := by
  rw [← (g_diff y0).lineDeriv_eq_fderiv, lineDeriv]
  have hline : (fun t : ℝ => g (y0 + t • v0)) = fun t =>
      (ρ + t * (1 / 4) + ehF1 (π / 2 + t)) * (1 / 4 + F1d (π / 2 + t)) + W2d (π / 2 + t) := by
    funext t; simp [g, y0, v0]
  rw [hline]
  have hs : HasDerivAt (fun t : ℝ => π / 2 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (π / 2)
  have hf1 : HasDerivAt (fun t : ℝ => ehF1 (π / 2 + t)) (F1d (π / 2)) 0 :=
    HasDerivAt.comp_const_add (π / 2) 0 (by rw [add_zero]; exact hF1 (π / 2))
  have hf1d : HasDerivAt (fun t : ℝ => F1d (π / 2 + t)) (F1dd (π / 2)) 0 :=
    HasDerivAt.comp_const_add (π / 2) 0 (by rw [add_zero]; exact hF1d (π / 2))
  have hw2d : HasDerivAt (fun t : ℝ => W2d (π / 2 + t)) (W2dd (π / 2)) 0 :=
    HasDerivAt.comp_const_add (π / 2) 0 (by rw [add_zero]; exact hW2d (π / 2))
  have hlin : HasDerivAt (fun t : ℝ => ρ + t * (1 / 4)) (1 / 4) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 / 4 : ℝ)).const_add ρ
  have hall := ((hlin.fun_add hf1).fun_mul (hf1d.const_add (1 / 4))).fun_add hw2d
  refine hall.deriv.trans ?_
  simp [F1d_pi2, F1dd_pi2, W2dd_pi2, ehF1_pi2]
  norm_num

lemma y0_mem : y0 ∈ ehEstimateRegion := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [y0]; exact x1_pos.le
  · simp [y0]; positivity
  · simp [y0]
  · simp only [y0]; simp; rw [ehV, W1_x1, ehW2_pi2]; norm_num
  · left; simp [y0]; exact x1_pos.ne'
  · simp only [ehCriticalHamiltonian, y0]; simp
    simp only [ehF1_pi2, add_zero]; rw [ρ_sq, ehR2]; ring
  · intro h
    have h1 : fderiv ℝ ehCriticalHamiltonian y0 ![1, 0, 0, 0] = ρ := by
      rw [← (H_diff y0).lineDeriv_eq_fderiv, lineDeriv]
      have hline : (fun t : ℝ => ehCriticalHamiltonian (y0 + t • ![1, 0, 0, 0])) = fun t =>
          ((ρ + t + ehF1 (π / 2)) ^ 2 + (-ehF2 x1 + ehF2 x1) ^ 2) / 2
            + ehV x1 (π / 2) := by
        funext t; simp [ehCriticalHamiltonian, y0]
      rw [hline]
      have hl : HasDerivAt (fun t : ℝ => ρ + t + ehF1 (π / 2)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add ρ).add_const (ehF1 (π / 2))
      have hall := (((hl.fun_pow 2).add_const ((-ehF2 x1 + ehF2 x1) ^ 2)).div_const 2).add_const
        (ehV x1 (π / 2))
      refine hall.deriv.trans ?_
      simp [ehF1_pi2]
    rw [h] at h1
    simp at h1
    exact ρ_pos.ne' h1.symm
  · intro s t hst
    simp only [y0]; simp
    rw [ehDetUW, ehDs, ehCt, ddF1, ddF2, ddW1, ddW2, dW1, dW2, F1dd_pi2, W2dd_pi2, W2d_pi2]
    rw [← ρ]
    have ht : t ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (t - 1)]
    have hρ := ρ_pos
    have hρle := ρ_le
    have hsq := ρ_sq
    rw [R_val] at hsq ⊢
    rw [W1d_x1, W1dd_x1, F2dd_x1]
    have key : ρ * t ≤ 50811 / 200 := by
      rcases le_or_gt t 0 with h | h
      · nlinarith
      · nlinarith
    nlinarith [key]

end EHHessianCounterexample

open EHHessianCounterexample in
theorem solution :
    ¬ (∀ (y : Phase) (hy : y ∈ ehEstimateRegion),
      HasPositiveTangentialHessianOn ehCriticalHamiltonian {y}) := by
  intro h
  obtain ⟨_, hpos⟩ := h y0 y0_mem
  have hv : v0 ≠ 0 := by
    intro hv
    have := congrFun hv 3
    simp [v0] at this
  have h1 := hpos y0 rfl v0 hv (by rw [fderiv_H_v0]; simp [g, y0, ehF1_pi2, F1d_pi2, W2d_pi2]; norm_num)
  have hfun : (fun x => fderiv ℝ ehCriticalHamiltonian x v0) = g := funext fderiv_H_v0
  rw [hfun, fderiv_g_v0] at h1
  norm_num at h1
