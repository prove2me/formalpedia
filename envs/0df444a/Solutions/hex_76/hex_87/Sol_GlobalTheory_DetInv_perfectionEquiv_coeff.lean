-- Prove2me | solution 1 for GlobalTheory.DetInv.perfectionEquiv_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:24:55.459654+00:00
-- url     : https://prove2.me/submissions/3c294a42-2cb3-43a6-bda4-b957115d2a20

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_e8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineThetaNatural
import Definitions.hex_41.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (e : R ≃+* R) (x : Perfection R p) (n : ℕ) :
    Perfection.coeff R p n (perfectionEquiv p e x) = e (Perfection.coeff R p n x) :=
  Perfection.coeff_map p (e : R →+* R) x n
end GlobalTheory.DetInv
