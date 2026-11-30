-- Prove2me | solution 1 for GlobalTheory.Harm.cross_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:30:38.587836+00:00
-- url     : https://prove2.me/submissions/ef2f30c1-c540-4573-b2ab-00f7f824d6f4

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
theorem _root_.solution (t : T) (a : Fin p) (b : Fin q) (P Q Q' : Poly R T p q κ) :
    cross t a b P (Q + Q') = cross t a b P Q + cross t a b P Q' := by
  simp only [cross, map_add, mul_add, Finset.sum_add_distrib]
end GlobalTheory.Harm
