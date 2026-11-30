-- Prove2me | solution 1 for GlobalTheory.T.sizes_rank_and_poly_counts_le_TOv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:32:40.444629+00:00
-- url     : https://prove2.me/submissions/0562d9bf-b465-4c41-b05c-d3251b540804

import Mathlib
import Definitions.hex_1f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankPolysLeTO
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_ac.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankPolysLeTOStatement
import Theorems.hex_a7.hex_97.Thm_GlobalTheory_EX_szRow_rank_polys_le_TO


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
theorem _root_.solution : SzRow (fun C D L => (((D.R.f * D.R.r.choose 2 : ℕ) + 2) * (nWv D.R L.sc : ℕ) + 2 * D.R.r ≤ (TOv L.sc : ℕ)) ∧ (40 * ((D.R.f * D.R.r.choose 2 : ℕ) + 2) ≤ (TOv L.sc : ℕ)) ∧ (11 * (D.R.f * D.R.r.choose 2 : ℕ) ^ 2 ≤ (TOv L.sc : ℕ)) ∧ (D.R.r + 2 * (2 * 5 ^ 4 * D.R.r) * ((D.R.f * D.R.r.choose 2 : ℕ) + 1) ≤ (TOv L.sc : ℕ))) := by
  first | exact @GlobalTheory.EX.szRow_rank_polys_le_TO | exact GlobalTheory.EX.szRow_rank_polys_le_TO | (intros; apply GlobalTheory.EX.szRow_rank_polys_le_TO <;> assumption)
end _root_.GlobalTheory.T
