-- Prove2me | solution 1 for Formalism.MainNotions.DIV.size_settings_family_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:37.973661+00:00
-- url     : https://prove2.me/submissions/74d1e52c-7e57-4b9d-8bbb-0c25770ee7d6

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_b1.hex_d9.Thm_Formalism_MainNotions_DIV_size_settings_family_of_constants
import Theorems.hex_e8.hex_c6.Thm_Formalism_MainNotions_DIV_own_bounds_of_Large

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (𝒞 : Formalism.MainNotions.FamClass) :
    Formalism.MainNotions.Closed 𝒞 (fun Fm _ => Formalism.MainNotions.TuSize Fm → ∀ Cq : ℝ, Cq ≤ 2 * Fm.Ct + 5 →
      placeRankTwoOne.SlopeSettingFamily Fm (Fm.CYL + 1) Fm.CP Fm.eP Cq) :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨10 ^ 3, fun _ => 0, fun _ => 0, fun l => l.getD 0 0⟩, fun Fm CH _ hL hTu Cq hCq =>
    let hb := own_bounds_of_Large Fm _ CH hL le_rfl (fun _ => le_rfl)
    size_settings_family_of_constants Fm hTu Cq hCq hb.2 hb.1⟩⟩
end Formalism.MainNotions.DIV
