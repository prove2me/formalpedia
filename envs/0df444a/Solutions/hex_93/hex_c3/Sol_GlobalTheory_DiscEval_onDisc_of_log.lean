-- Prove2me | solution 1 for GlobalTheory.DiscEval.onDisc_of_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:39.779946+00:00
-- url     : https://prove2.me/submissions/d896ef7b-6274-4203-a7e8-5f0f6b8abd2d

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval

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
theorem _root_.solution {π : A} (hπ : π ∣ (p : A)) {q : ℕ} (hq : 1 < q) {L : PowerSeries K}
    (hL : ∀ k, ∃ b : A, a π ^ Nat.log q k * coeff k L = a b) : OnDisc p a L := fun M hM => by
  refine ⟨M, fun k => ?_⟩
  obtain ⟨b, hb⟩ := hL k
  obtain ⟨c, hc⟩ := hπ
  have h1 : Nat.log q k ≤ M + k / M := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    refine (Nat.log_lt_of_lt_pow hk.ne' ?_).le
    rw [pow_add]
    refine (Nat.lt_mul_div_succ k hM).trans_le (Nat.mul_le_mul (Nat.lt_pow_self hq).le (Nat.lt_pow_self hq))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
  refine ⟨c ^ Nat.log q k * (p : A) ^ d * b, ?_⟩
  have h2 : (p : K) = a π * a c := by rw [← map_mul, ← hc, map_natCast]
  simp only [hd, map_mul, map_pow, map_natCast, ← hb, pow_add]
  rw [show (p : K) ^ Nat.log q k = (a π * a c) ^ Nat.log q k by rw [h2]]
  ring
end GlobalTheory.DiscEval
