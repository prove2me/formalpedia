-- Prove2me | solution 1 for GlobalTheory.DiscEval.IsEval.C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:05:55.77574+00:00
-- url     : https://prove2.me/submissions/69e9df8c-4597-42c3-a963-fa16d86b065c

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Theorems.hex_e4.hex_0b.Thm_GlobalTheory_DiscEval_Tends_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}
namespace GlobalTheory.DiscEval
namespace IsEval
theorem _root_.solution (hp : IsUnit (p : B)) {c : K} (hc : ∃ (D : ℕ) (z : C), (p : B) ^ D * κ c = i z)
    {L : PowerSeries K} {x y : B} (h : IsEval p i κ L x y) : IsEval p i κ (PowerSeries.C c * L) x (κ c * y) := by
  have := Tends.mul_left hp hc h
  intro r
  simpa only [psum, coeff_C_mul, map_mul, mul_sum, mul_assoc] using this r
end IsEval
end GlobalTheory.DiscEval
