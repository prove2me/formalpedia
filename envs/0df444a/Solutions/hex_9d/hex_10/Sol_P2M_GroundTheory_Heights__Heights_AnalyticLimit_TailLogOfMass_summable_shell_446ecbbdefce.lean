-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_summable_shell_446ecbbdefce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:35.218296+00:00
-- url     : https://prove2.me/submissions/61989261-0abb-414e-9b57-e034ea163fb9

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution (D : ℕ) : Summable fun k : ℕ => ((k : ℝ) + 2) ^ (D + 1) / 2 ^ k := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (D + 1) (r := 1 / 2) (by norm_num)
  have h2 := ((summable_nat_add_iff 2).2 hs).mul_left 4
  refine h2.congr fun n => ?_
  push_cast
  rw [one_div, inv_pow, pow_add]
  field_simp
  ring
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
