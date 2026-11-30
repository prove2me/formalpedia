-- Prove2me | solution 1 for GlobalTheory.T.sizes_TOv_sq_le_del_and_gap_mul_le_del
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:08:21.844884+00:00
-- url     : https://prove2.me/submissions/f2f7229e-a71d-4a4c-91f7-2648b4844a8c

import Mathlib
import Definitions.hex_fa.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowDelTOGap
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowDelTOGapStatement
import Theorems.hex_7b.hex_41.Thm_GlobalTheory_EX_szRow_Del_TO_gap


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
theorem _root_.solution : SzRow (fun C D L => ((((TOv L.sc : ℕ) : ℝ)) ^ 2 ≤ ((D.s.Del : ℚ) : ℝ)) ∧ ((((TOv L.sc : ℕ) : ℝ) + (D.R.f * D.R.r.choose 2 : ℕ) + 2) * (((TOv L.sc : ℕ) : ℝ) + (D.R.f * D.R.r.choose 2 : ℕ) + 2 + 2 * (D.R.N D.R.m : ℝ)) ≤ ((D.s.Del : ℚ) : ℝ))) := by
  first | exact @GlobalTheory.EX.szRow_Del_TO_gap | exact GlobalTheory.EX.szRow_Del_TO_gap | (intros; apply GlobalTheory.EX.szRow_Del_TO_gap <;> assumption)
end _root_.GlobalTheory.T
