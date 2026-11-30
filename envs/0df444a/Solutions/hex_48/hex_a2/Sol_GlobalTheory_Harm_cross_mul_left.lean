-- Prove2me | solution 1 for GlobalTheory.Harm.cross_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:30:42.186898+00:00
-- url     : https://prove2.me/submissions/e0172085-bc87-49f9-b98c-74e91548e12d

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (a : Fin p) (b : Fin q) (P P' Q : Poly R T p q κ) :
    cross t a b (P * P') Q = cross t a b P Q * P' + P * cross t a b P' Q := by
  simp only [cross, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring
end GlobalTheory.Harm
