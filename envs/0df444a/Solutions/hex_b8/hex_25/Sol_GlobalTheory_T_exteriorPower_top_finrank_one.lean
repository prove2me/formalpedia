-- Prove2me | solution 1 for GlobalTheory.T.exteriorPower_top_finrank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:56.5636+00:00
-- url     : https://prove2.me/submissions/16d86ec1-d321-4eff-8ad2-bd0814687652

import Mathlib
import Definitions.hex_93.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTopFinrankOne
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTopFinrankOneStatement
import Theorems.hex_f6.hex_4a.Thm_GlobalTheory_topWedge_line_and_nonzero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (V : Type) [AddCommGroup V] [Module C V] (h N : ℕ) (g : Fin h → V), Submodule.span C (Set.range g) = ⊤ → Module.finrank C V = N → Module.finrank C (⋀[C]^N V) = 1 ∧ ∃ s : Fin N → Fin h, exteriorPower.ιMulti C N (g ∘ s) ≠ 0 := by
  first | exact @GlobalTheory.topWedge_line_and_nonzero | exact GlobalTheory.topWedge_line_and_nonzero | (intros; apply GlobalTheory.topWedge_line_and_nonzero <;> assumption)
end _root_.GlobalTheory.T
