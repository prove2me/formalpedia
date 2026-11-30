-- Prove2me | solution 1 for GlobalTheory.Proof.sandwich_datum_actions_ring_homs.actions_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:34:36.1048+00:00
-- url     : https://prove2.me/submissions/e6dbe181-4075-4e7a-b1d1-03760f664b88

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_46.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumActionsRingHoms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.sandwich_datum_actions_ring_homs
namespace GlobalTheory.Proof.sandwich_datum_actions_ring_homs
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ), (∃ ρ : Λ →+* Matrix (Fin h) (Fin h) O, ⇑ρ = actT D) ∧ (∃ ρ : Λ →+* Matrix (Fin h) (Fin h) O, ⇑ρ = actH D) := by
  intro p _ O _ _ _ ε Λ _ _ h D
  exact ⟨⟨(RingHom.mapMatrix (padicToO p O)).comp (D.ρT : Λ →+* Matrix (Fin h) (Fin h) ℤ_[p]), rfl⟩,
    ⟨(RingHom.mapMatrix (WittVector.fontaineTheta O p)).comp D.ρM, rfl⟩⟩
end GlobalTheory.Proof.sandwich_datum_actions_ring_homs
