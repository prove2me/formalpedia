-- Prove2me | solution 1 for GlobalTheory.DetInv.tiltEquiv_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:13.915258+00:00
-- url     : https://prove2.me/submissions/9ce38470-6083-4398-b5bd-01a06aad9ab1

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_e8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineThetaNatural
import Definitions.hex_41.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphism
import Theorems.hex_76.hex_87.Thm_GlobalTheory_DetInv_perfectionEquiv_coeff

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
theorem _root_.solution (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    (γ : O ≃+* O) (x : PreTilt O p) (n : ℕ) (y : O)
    (hy : PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : O)}) y) :
    PreTilt.coeff n (tiltEquiv p γ x) = Ideal.Quotient.mk (Ideal.span {(p : O)}) (γ y) := by
  have : PreTilt.coeff n (tiltEquiv p γ x) = modPEquiv p γ (PreTilt.coeff n x) :=
    perfectionEquiv_coeff p (modPEquiv p γ) x n
  rw [this, hy]
  exact Ideal.quotientEquiv_mk _ _ γ _ y
end GlobalTheory.DetInv
