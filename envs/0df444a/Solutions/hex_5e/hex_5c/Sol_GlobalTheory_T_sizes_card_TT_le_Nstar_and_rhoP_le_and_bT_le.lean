-- Prove2me | solution 1 for GlobalTheory.T.sizes_card_TT_le_Nstar_and_rhoP_le_and_bT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:38:58.89661+00:00
-- url     : https://prove2.me/submissions/e64dc8e1-d853-4907-ab5e-1064bed00d77

import Mathlib
import Definitions.hex_dc.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTopsBandBottoms
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTopsBandBottomsStatement
import Theorems.hex_59.hex_78.Thm_GlobalTheory_EX_szRow_tops_band_bottoms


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
theorem _root_.solution : SzRow (fun C D L => ((D.host.TT.card : ℝ) ≤ Nstar L) ∧ (rhoP L C.P.Crho ≤ L.sc.x ^ (-2 : ℝ)) ∧ (∀ t, (L.bT t : ℝ) ≤ L.sc.b' + Nstar L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k)) := by
  first | exact @GlobalTheory.EX.szRow_tops_band_bottoms | exact GlobalTheory.EX.szRow_tops_band_bottoms | (intros; apply GlobalTheory.EX.szRow_tops_band_bottoms <;> assumption)
end _root_.GlobalTheory.T
