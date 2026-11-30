-- Prove2me | solution 1 for GlobalTheory.T.exteriorPower_span_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:57:12.219484+00:00
-- url     : https://prove2.me/submissions/f61a245a-0d8b-4403-9530-acea888d8d7b

import Mathlib
import Definitions.hex_43.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerSpanOfLattice
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_48.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerSpanOfLatticeStatement
import Theorems.hex_89.hex_5c.Thm_P2M_GlobalTheory_span__Multi_span_range_eq_62edba68f10a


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
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (h N : ℕ) (g : Fin h → V), Submodule.span O {w : ⋀[C]^N V | ∃ x : Fin N → V, (∀ i, x i ∈ (Submodule.span O (Set.range g) : Set V)) ∧ w = exteriorPower.ιMulti C N x} = Submodule.span O (Set.range (fun s : Fin N → Fin h => exteriorPower.ιMulti C N (g ∘ s))) := by
  first | exact @GlobalTheory.span_ιMulti_span_range_eq | exact GlobalTheory.span_ιMulti_span_range_eq | (intros; apply GlobalTheory.span_ιMulti_span_range_eq <;> assumption)
end _root_.GlobalTheory.T
