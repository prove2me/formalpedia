-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.sphereCard_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:22.296433+00:00
-- url     : https://prove2.me/submissions/6de01515-8107-4fe4-803f-317449476faa

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_17.hex_53.Thm_GlobalTheory_FiniteOrders_card_norm_eq_one
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_FiniteOrders_sphereCard_succ
import Theorems.hex_0e.hex_bb.Thm_GlobalTheory_FiniteOrders_sphereCard_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (n : ℕ) :
    (q : ℤ) * sphereCard K n 1 = q ^ n * (q ^ n - (-1) ^ n) ∧
    (q : ℤ) * sphereCard K n 0 = q ^ (2 * n) + (-1) ^ n * (q - 1) * q ^ n := by
  classical
  have := Fintype.ofFinite K
  have hcard : (Fintype.card K : ℤ) = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hq]; push_cast; rfl
  have step : ∀ (n : ℕ) (c : K), star c = c → (sphereCard K (n + 1) c : ℤ) =
      q ^ 2 * sphereCard K n 1 + (Nat.card {u : K // u * star u = c} : ℤ) *
        (sphereCard K n 0 - sphereCard K n 1) := by
    intro n c hc
    rw [sphereCard_succ]
    push_cast
    have : ∀ t : K, (sphereCard K n (c - t * star t) : ℤ) = sphereCard K n 1 +
        if t * star t = c then (sphereCard K n 0 - sphereCard K n 1 : ℤ) else 0 := by
      intro t
      split_ifs with h
      · simp [h]
      · rw [sphereCard_eq_one hs n (by simp [hc, mul_comm]) (sub_ne_zero.2 (Ne.symm h)), add_zero]
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, hcard, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  induction n with
  | zero =>
    constructor
    · have : IsEmpty {x : Fin 0 → K // ∑ i, x i * star (x i) = 1} := ⟨fun x => by simpa using x.2⟩
      simp [sphereCard]
    · have : Unique {x : Fin 0 → K // ∑ i, x i * star (x i) = 0} :=
        uniqueOfSubsingleton ⟨0, by simp⟩
      simp only [sphereCard, Nat.card_unique]
      simp
  | succ n ih =>
    obtain ⟨h1, h0⟩ := ih
    have c0 : Nat.card {u : K // u * star u = 0} = 1 := by
      have : Unique {u : K // u * star u = 0} :=
        ⟨⟨⟨0, by simp⟩⟩, fun u => Subtype.ext (by simpa using u.2)⟩
      exact Nat.card_unique
    rw [step n 1 (star_one K), step n 0 (star_zero K), card_norm_eq_one hq hs, c0]
    push_cast
    constructor
    · linear_combination (q ^ 2 - q - 1) * h1 + (q + 1) * h0
    · linear_combination (q ^ 2 - 1) * h1 + h0
end GlobalTheory.FiniteOrders
