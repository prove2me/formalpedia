-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.intLattice_le_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:14.813066+00:00
-- url     : https://prove2.me/submissions/b9ec1045-bea7-4bb8-8129-0a3cde2b7e68

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution (A : Matrix (Fin n) (Fin n) O) : intLattice F A ≤ stdLattice O F n := by
  rintro _ ⟨v, rfl⟩
  exact ⟨A *ᵥ v, rfl⟩
end GlobalTheory.MinusculeCosetsProof
