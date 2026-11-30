-- Prove2me | solution 1 for GlobalTheory.T.exists_basis_of_lattice_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:39.549439+00:00
-- url     : https://prove2.me/submissions/a9b17d11-9c68-4f8d-9e3b-795059598606

import Mathlib
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOfLatticeSpan
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_ce.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOfLatticeSpanStatement
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_exists_basis_span_eq_span_of_valuation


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
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (h N : ℕ) (g : Fin h → V), v.Integers O → Submodule.span C (Set.range g) = ⊤ → Module.finrank C V = N → ∃ b : Module.Basis (Fin N) C V, Submodule.span O (Set.range g) = Submodule.span O (Set.range b) := by
  first | exact @GlobalTheory.exists_basis_span_eq_span_of_valuation | exact GlobalTheory.exists_basis_span_eq_span_of_valuation | (intros; apply GlobalTheory.exists_basis_span_eq_span_of_valuation <;> assumption)
end _root_.GlobalTheory.T
