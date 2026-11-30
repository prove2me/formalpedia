-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.FPw.paK_integrable
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:19:59.670354+00:00
-- url     : https://prove2.me/submissions/4ec52774-9256-4652-a98a-2cd5487c0cd3

import Definitions.hex_f5.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_HfEqInner
import Definitions.hex_a5.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaUContinuous
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
theorem _root_.solution {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : Integrable (paK (ι := ι) q c)  := by
  have hg : Integrable (fun v : EuclideanSpace ℂ ι => Real.exp (-(1:ℝ) * ‖v‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℂ ι) (b := ((1 : ℝ) : ℂ))
      (by simp) 0 0
    refine h.norm.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  have hc : Continuous (paK (ι := ι) q c) := by
    unfold paK; fun_prop
  refine (hg.const_mul (Real.exp (((2*c : ℕ):ℝ)^2/4))).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  unfold paK
  rw [Real.norm_of_nonneg (by positivity)]
  have hw : Real.exp (-(q * Real.pi) * ‖v‖ ^ 2) ≤ Real.exp (-2 * ‖v‖^2) := by
    apply Real.exp_le_exp.mpr
    have h3 : (2:ℝ) ≤ q * Real.pi := by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg ‖v‖]
  have h1 : (1 + ‖v‖)^(2*c) ≤ Real.exp (((2*c : ℕ):ℝ) * ‖v‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  refine (mul_le_mul h1 hw (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (‖v‖ - ((2*c : ℕ):ℝ)/2)]
