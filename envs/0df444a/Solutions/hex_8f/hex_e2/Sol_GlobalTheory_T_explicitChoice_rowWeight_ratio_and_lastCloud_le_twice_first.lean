-- Prove2me | solution 1 for GlobalTheory.T.explicitChoice_rowWeight_ratio_and_lastCloud_le_twice_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:14:36.438765+00:00
-- url     : https://prove2.me/submissions/e27252e0-b08b-45b9-862c-5ed0e6721c1a

import Mathlib
import Definitions.hex_0b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceF
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_4e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceFStatement
import Theorems.hex_ef.hex_ea.Thm_GlobalTheory_EX_szRow_size_ratio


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
theorem _root_.solution : SzRow (fun C D L => (∀ j j' τ τ', 1 ≤ j → j ≤ D.R.m → 1 ≤ j' → j' ≤ D.R.m → wj D j τ ≤ L.sc.X'' D.R.n * wj D j' τ') ∧ (∀ τ (hm : 0 < D.R.m), (D.hc τ).b ⟨D.R.m - 1, by omega⟩ ≤ 2 * (D.hc τ).b ⟨0, hm⟩)) := by
  first | exact @GlobalTheory.EX.szRow_size_ratio | exact GlobalTheory.EX.szRow_size_ratio | (intros; apply GlobalTheory.EX.szRow_size_ratio <;> assumption)
end _root_.GlobalTheory.T
