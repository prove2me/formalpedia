-- Prove2me | solution 1 for GlobalTheory.Cong.exists_integral_unit_pairing_of_irreducible_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:21:09.98592+00:00
-- url     : https://prove2.me/submissions/660c1312-f514-4558-b3f4-420f79006d93

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralUnitPairingOfIrreducibleReductionA
import Theorems.hex_af.hex_d5.Thm_GlobalTheory_Cong_UnitPairing_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory GlobalTheory.Cong
namespace GlobalTheory.Cong
theorem _root_.solution : ∀ (R k : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k] [Algebra R k] [IsFractionRing R k] (a : ℕ) (B : Matrix (Fin a) (Fin a) R), (∀ W : Submodule (IsLocalRing.ResidueField R) (Fin a → IsLocalRing.ResidueField R), (∀ v ∈ W, (B.map (IsLocalRing.residue R)).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) → ∀ W : Submodule k (Fin a → k), W ≠ ⊥ → W ≠ ⊤ → ∃ w f : Fin a → R, (fun i => algebraMap R k (w i)) ∈ W ∧ (∀ y ∈ W, (fun i => algebraMap R k (f i)) ⬝ᵥ y = 0) ∧ IsUnit (f ⬝ᵥ B.mulVec w) := by
  intro R k _ _ _ _ _ _ a B hB W hW0 hWt
  exact UnitPairing.main B hB W hW0 hWt
end GlobalTheory.Cong
