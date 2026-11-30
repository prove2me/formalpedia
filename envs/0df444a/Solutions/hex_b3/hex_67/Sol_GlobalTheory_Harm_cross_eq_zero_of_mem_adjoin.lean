-- Prove2me | solution 1 for GlobalTheory.Harm.cross_eq_zero_of_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:00:37.441799+00:00
-- url     : https://prove2.me/submissions/d4a381b5-806c-4bf1-8f6c-5ed5a9156635

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_8d.hex_f4.Thm_GlobalTheory_Harm_cross_add_left
import Theorems.hex_91.hex_21.Thm_GlobalTheory_Harm_cross_add_right
import Theorems.hex_48.hex_a2.Thm_GlobalTheory_Harm_cross_mul_left
import Theorems.hex_d5.hex_fb.Thm_GlobalTheory_Harm_cross_mul_right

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
theorem _root_.solution (t : T) (a : Fin p) (b : Fin q) {s s' : Set (Poly R T p q κ)}
    (h : ∀ u ∈ s, ∀ v ∈ s', cross t a b u v = 0) {P Q : Poly R T p q κ}
    (hP : P ∈ Algebra.adjoin R s) (hQ : Q ∈ Algebra.adjoin R s') : cross t a b P Q = 0 := by
  induction hP using Algebra.adjoin_induction with
  | mem u hu =>
    induction hQ using Algebra.adjoin_induction with
    | mem v hv => exact h u hu v hv
    | algebraMap r => exact cross_C_right _ _ _ _ _
    | add x y _ _ hx hy => rw [cross_add_right, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [cross_mul_right, hx, hy, zero_mul, mul_zero, add_zero]
  | algebraMap r => exact cross_C_left _ _ _ _ _
  | add x y _ _ hx hy => rw [cross_add_left, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [cross_mul_left, hx, hy, zero_mul, mul_zero, add_zero]
end GlobalTheory.Harm
