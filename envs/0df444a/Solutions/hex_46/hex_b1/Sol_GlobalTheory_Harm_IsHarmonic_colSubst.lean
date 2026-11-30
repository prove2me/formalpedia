-- Prove2me | solution 1 for GlobalTheory.Harm.IsHarmonic.colSubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:11:05.516521+00:00
-- url     : https://prove2.me/submissions/6135502d-73b3-475e-a113-298364398033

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
variable [Fintype κ] [Fintype κ']
namespace GlobalTheory.Harm
namespace IsHarmonic
theorem _root_.solution [DecidableEq κ] {A : T → Matrix κ κ' R} {B : T → Matrix κ' κ R}
    (h : ∀ t, A t * B t = 1) {P : Poly R T p q κ} (hP : IsHarmonic P) :
    IsHarmonic (colSubst A B P) := fun t a b => by
  rw [laplacian_colSubst_of_mul_eq_one A B (h t), hP, map_zero]
end IsHarmonic
end GlobalTheory.Harm
