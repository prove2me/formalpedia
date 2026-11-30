-- Prove2me | solution 1 for GlobalTheory.DiscEval.term_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:02:00.602495+00:00
-- url     : https://prove2.me/submissions/996c3f4e-61f1-4ae6-aa85-ddaeb478bc09

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Theorems.hex_56.hex_6e.Thm_GlobalTheory_DiscEval_two_mul_div_le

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
theorem _root_.solution (h : ∀ c, i (o c) = κ (a c)) {L : PowerSeries K} {M D : ℕ}
    (hD : ∀ k : ℕ, ∃ b : A, (p : K) ^ (D + k / (M * 2)) * coeff k L = a b) {k n : ℕ} (hk : k ≤ n) {z : C}
    (hz : (p : C) ^ (n / M) ∣ z) :
    ∃ w : C, (p : B) ^ D * (κ (coeff k L) * i z) = i ((p : C) ^ (n / (M * 2)) * w) := by
  obtain ⟨b, hb⟩ := hD k
  obtain ⟨w, rfl⟩ := hz
  have h1 : k / (M * 2) + n / (M * 2) ≤ n / M :=
    (Nat.add_le_add_right (Nat.div_le_div_right hk) _).trans (two_mul_div_le n M)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
  have h2 := congrArg κ hb
  refine ⟨(p : C) ^ d * o b * w, ?_⟩
  simp only [map_mul, map_pow, map_natCast, h, hd, ← h2]
  ring
end GlobalTheory.DiscEval
