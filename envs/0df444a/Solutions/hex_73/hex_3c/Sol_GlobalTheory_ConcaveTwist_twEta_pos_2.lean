-- Prove2me | solution 2 for GlobalTheory.ConcaveTwist.twEta_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:11:19.211425+00:00
-- url     : https://prove2.me/submissions/aa684beb-0026-4413-a962-91c1394d8bb1

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
import Theorems.hex_ac.hex_8b.Thm_GlobalTheory_ConcaveTwist_twV_gt
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.ConcaveTwist
namespace GlobalTheory.ConcaveTwist
theorem _root_.solution (T y : ℝ) (hy : -1/4 < y) : 0 < twEta T y := by
  have hv := twV_gt T y hy
  have hw : 0 < 1 + twV T y := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hw
  have hi : (1 + twV T y)⁻¹ < 4/3 := by
    rw [inv_lt_comm₀ hw (by norm_num)]; linarith
  unfold twEta; linarith
end GlobalTheory.ConcaveTwist
