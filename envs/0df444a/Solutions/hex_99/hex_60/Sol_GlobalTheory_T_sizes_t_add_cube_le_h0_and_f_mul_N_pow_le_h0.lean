-- Prove2me | solution 1 for GlobalTheory.T.sizes_t_add_cube_le_h0_and_f_mul_N_pow_le_h0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:08:09.788757+00:00
-- url     : https://prove2.me/submissions/73238016-1253-4de3-a3da-cfa91b3f7404

import Mathlib
import Definitions.hex_40.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowGapFunFN
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_bd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowGapFunFNStatement
import Theorems.hex_52.hex_9f.Thm_GlobalTheory_EX_szRow_gap_fun_fN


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
theorem _root_.solution : SzRow (fun C D L => ((D.R.t : ℝ) + 2 * ((D.R.k : ℝ) + D.R.m * (D.R.t + (D.R.r + 6) + 1)) ^ 3 + 1 ≤ h0 L) ∧ ((D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ C.P.Ch0N ≤ h0 L)) := by
  first | exact @GlobalTheory.EX.szRow_gap_fun_fN | exact GlobalTheory.EX.szRow_gap_fun_fN | (intros; apply GlobalTheory.EX.szRow_gap_fun_fN <;> assumption)
end _root_.GlobalTheory.T
