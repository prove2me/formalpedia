-- Prove2me | solution 1 for GlobalTheory.LoopC.GramSize.one_le_locSize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:58.364053+00:00
-- url     : https://prove2.me/submissions/08c9c7e4-f567-4afe-878b-cb7cb53a90be

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
import Theorems.hex_15.hex_5a.Thm_P2M_GlobalTheory_LoopC_GramSize_one_le_prod___e9b4243aa4d4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
namespace GlobalTheory.LoopC.GramSize
theorem _root_.solution (D : D7) (b C : ℝ) (Z : GramM D) (τ : D.what₂.Tau) : 1 ≤ locSize D b C Z τ := by
  unfold locSize
  exact GlobalTheory.LoopC.GramSize.one_le_prod'' _ _ (fun l _ => le_max_left _ _)
end GlobalTheory.LoopC.GramSize
