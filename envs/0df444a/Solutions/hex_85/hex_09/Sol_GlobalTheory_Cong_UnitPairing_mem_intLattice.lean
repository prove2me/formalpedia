-- Prove2me | solution 1 for GlobalTheory.Cong.UnitPairing.mem_intLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:55:45.930465+00:00
-- url     : https://prove2.me/submissions/4757105d-8bc2-4cbf-bdbd-8ee5ba313a97

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralUnitPairingOfIrreducibleReductionA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.UnitPairing
open IsLocalRing
variable {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]
  [Algebra R k] [IsFractionRing R k] {a : ℕ}
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R k]
namespace GlobalTheory.Cong.UnitPairing
theorem _root_.solution {W : Submodule k (Fin a → k)} {x : Fin a → R} :
    x ∈ intLattice (R := R) W ↔ (fun i => algebraMap R k (x i)) ∈ W := Iff.rfl
end GlobalTheory.Cong.UnitPairing
