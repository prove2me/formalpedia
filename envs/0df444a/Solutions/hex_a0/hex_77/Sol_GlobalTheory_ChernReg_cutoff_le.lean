-- Prove2me | solution 1 for GlobalTheory.ChernReg.cutoff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:01:11.127669+00:00
-- url     : https://prove2.me/submissions/0573e331-ea2e-4628-aa48-9bd6e1a2a6ea

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix MeasureTheory Set Complex
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory.CxPts GlobalTheory.ShFam
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}
variable (b : V d → Matrix (Fin d) (Fin d) ℂ)
namespace GlobalTheory.ChernReg
theorem _root_.solution (t : ℝ) : cutoff t ≤ 2 := by
  unfold cutoff
  split_ifs with h
  · have h₁ := Real.pow_div_factorial_le_exp (1 - t)⁻¹ (inv_pos.2 (sub_pos.2 h)).le 2
    rw [← neg_sub 1 t, inv_neg, Real.exp_neg, ← inv_pow, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    norm_num [Nat.factorial] at h₁ ⊢
    linarith
  · exact zero_le_two
end GlobalTheory.ChernReg
