-- Prove2me | solution 1 for GlobalTheory.DiscEval.exists_isEval_rate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:20.243053+00:00
-- url     : https://prove2.me/submissions/8a81f1e8-b8bd-44b1-9839-cc6ec1b9db20

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Theorems.hex_f6.hex_7e.Thm_GlobalTheory_DiscEval_exists_sum
import Theorems.hex_65.hex_a9.Thm_GlobalTheory_DiscEval_pow_div_dvd
import Theorems.hex_a4.hex_e9.Thm_GlobalTheory_DiscEval_exists_pos_pow
import Theorems.hex_7c.hex_a0.Thm_GlobalTheory_DiscEval_term_bound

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
theorem _root_.solution [IsPrecomplete (Ideal.span {(p : C)}) C] (hp : IsUnit (p : B))
    (h : ∀ c, i (o c) = κ (a c)) {L : PowerSeries K} (hL : OnDisc p a L) {x : C}
    (hx : ∃ M : ℕ, (p : C) ∣ x ^ M) : ∃ y : B, IsEval p i κ L (i x) y ∧ ∃ D N : ℕ, 0 < N ∧
      (∀ k, ∃ w : C, (p : B) ^ D * (κ (coeff k L) * i x ^ k) = i ((p : C) ^ (k / N) * w)) ∧
      ∀ n, ∃ w : C, (p : B) ^ D * (psum κ L (i x) n - y) = i ((p : C) ^ (n / N) * w) := by
  obtain ⟨M, hM, hx⟩ := exists_pos_pow hx
  have hN : 0 < M * 2 := by omega
  obtain ⟨D, hD⟩ := hL (M * 2) hN
  have ht := fun k => term_bound h hD (le_refl k) (pow_div_dvd hx k)
  simp only [map_pow i x] at ht
  choose w hw using id ht
  obtain ⟨S, hS⟩ := exists_sum hN (fun k => (p : C) ^ (k / (M * 2)) * w k) fun k => dvd_mul_right _ _
  obtain ⟨u, hu⟩ := (hp.pow D).exists_right_inv
  have hr : ∀ n, ∃ w : C, (p : B) ^ D * (psum κ L (i x) n - u * i S) = i ((p : C) ^ (n / (M * 2)) * w) :=
    fun n => (hS n).imp fun z hz => by
      rw [← hz, map_sub, map_sum, mul_sub, ← mul_assoc, hu, one_mul, psum, mul_sum]
      simp only [hw]
  refine ⟨u * i S, fun r => ⟨(D + r) * (M * 2), fun n hn => ?_⟩, D, M * 2, hN, ht, hr⟩
  obtain ⟨z, hz⟩ := hr n
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((Nat.le_div_iff_mul_le hN).2 hn)
  refine ⟨(p : C) ^ d * z, (hp.pow D).mul_left_cancel ?_⟩
  simp only [hz, hd, map_mul, map_pow, map_natCast]
  ring
end GlobalTheory.DiscEval
