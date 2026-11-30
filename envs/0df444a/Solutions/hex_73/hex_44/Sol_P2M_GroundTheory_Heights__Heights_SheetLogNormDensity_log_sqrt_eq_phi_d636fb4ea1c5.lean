-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_log_sqrt_eq_phi_d636fb4ea1c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:26:32.027225+00:00
-- url     : https://prove2.me/submissions/2c28e014-faa5-4739-a07b-84535809a641

import Mathlib
import Definitions.hex_08.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetLogNormDens
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Theorems.hex_48.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FubiniLevi_sqSum_nonneg_41101420cfdf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix ComplexSets
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
noncomputable section
open GroundTheory.Heights₂.Heights.SheetLogNormDensity
namespace GroundTheory.Heights₂.Heights.SheetLogNormDensity
theorem _root_.solution {m : ℕ} (w : Fin m → ℂ) : Real.log √(∑ i, ‖w i‖ ^ 2) = phi w := by
  have h : (∑ i, ‖w i‖ ^ 2) = sqSum w := rfl
  rw [h, Real.log_sqrt (sqSum_nonneg w), phi]
  ring
end GroundTheory.Heights₂.Heights.SheetLogNormDensity
