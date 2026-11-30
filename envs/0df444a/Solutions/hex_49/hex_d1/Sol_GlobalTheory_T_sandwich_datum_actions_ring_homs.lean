-- Prove2me | solution 1 for GlobalTheory.T.sandwich_datum_actions_ring_homs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:53.304883+00:00
-- url     : https://prove2.me/submissions/00696540-abf9-4d60-8087-945dc3730d3f

import Mathlib
import Definitions.hex_46.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumActionsRingHoms
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_5d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumActionsRingHomsStatement
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_Proof_sandwich_datum_actions_ring_homs_actions_ringHom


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ), (∃ ρ : Λ →+* Matrix (Fin h) (Fin h) O, ⇑ρ = actT D) ∧ (∃ ρ : Λ →+* Matrix (Fin h) (Fin h) O, ⇑ρ = actH D) := by
  first | exact @GlobalTheory.Proof.sandwich_datum_actions_ring_homs.actions_ringHom | exact GlobalTheory.Proof.sandwich_datum_actions_ring_homs.actions_ringHom | (intros; apply GlobalTheory.Proof.sandwich_datum_actions_ring_homs.actions_ringHom <;> assumption)
end _root_.GlobalTheory.T
