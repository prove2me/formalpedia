-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.polydiscCutoff_eq_zero_of_not_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:33.861566+00:00
-- url     : https://prove2.me/submissions/8b26136f-df3e-4a9b-ad6f-f0c61d2bfa35

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Theorems.hex_40.hex_ee.Thm_P2M_ReciprocityTheory_AnForm_P_cut__of_ge_41c0fdef7147

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {e : ℕ} {z : Fin e → ℂ} (hz : z ∉ ball (0 : Fin e → ℂ) (9 / 8)) :
    cutP z = 0 := by
  unfold cutP
  rw [mem_ball_zero_iff, not_lt] at hz
  obtain ⟨i, hi⟩ : ∃ i, 9 / 8 ≤ ‖z i‖ := by
    by_contra hcon
    push_neg at hcon
    have h3 : ‖z‖ < 9 / 8 := (pi_norm_lt_iff (by norm_num)).mpr hcon
    linarith
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h2 : 81 / 64 ≤ ‖z i‖ ^ 2 := by nlinarith
  rw [cutψ_of_ge h2, sub_self]
end ReciprocityTheory.AnForm.P
