-- Prove2me | solution 1 for GlobalTheory.T.sizes_PP_and_dim_and_TOv_le_x_rpow_Ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:35.012042+00:00
-- url     : https://prove2.me/submissions/71de688c-811f-45a5-8d79-7055d1beb3d5

import Mathlib
import Definitions.hex_b6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowPpDimToLeRpow
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_58.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowPpDimToLeRpowStatement
import Theorems.hex_8d.hex_05.Thm_GlobalTheory_EX_szRow_pp_dim_to_le_rpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SzRow (fun C D L => ((C.T.CP * zBase L ^ C.T.eP) ≤ L.sc.x ^ L.Ct) ∧ (((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) ≤ L.sc.x ^ L.Ct) ∧ (((TOv L.sc : ℕ) : ℝ) ≤ L.sc.x ^ L.Ct)) := by
  first | exact @GlobalTheory.EX.szRow_pp_dim_to_le_rpow | exact GlobalTheory.EX.szRow_pp_dim_to_le_rpow | (intros; apply GlobalTheory.EX.szRow_pp_dim_to_le_rpow <;> assumption)
end _root_.GlobalTheory.T
