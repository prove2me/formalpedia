-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.polydiscCutoff_eq_one_of_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:27.803534+00:00
-- url     : https://prove2.me/submissions/ac18f618-9313-4dae-9cf5-907a28aaf8b7

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Theorems.hex_9d.hex_a8.Thm_P2M_ReciprocityTheory_AnForm_P_cut__of_le_3479f79aa61b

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
theorem _root_.solution {e : ℕ} {z : Fin e → ℂ} (hz : z ∈ ball (0 : Fin e → ℂ) 1) : cutP z = 1 := by
  unfold cutP
  apply Finset.prod_eq_one
  intro i _
  have h1 : ‖z i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm z i) (mem_ball_zero_iff.mp hz)
  have h2 : ‖z i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z i)]
  rw [cutψ_of_le h2, sub_zero]
end ReciprocityTheory.AnForm.P
