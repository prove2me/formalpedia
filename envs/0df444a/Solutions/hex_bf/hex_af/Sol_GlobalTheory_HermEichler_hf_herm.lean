-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:00:15.509324+00:00
-- url     : https://prove2.me/submissions/7a1b61e2-5ba6-434c-b403-12642e3698ad

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
namespace GlobalTheory.HermEichler
theorem _root_.solution (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) (v w : Fin n → R) :
    hf c J w v = c (hf c J v w) := by
  simp only [hf, dotProduct, Matrix.mulVec, map_sum, map_mul, hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hJ]; ring
end GlobalTheory.HermEichler
