-- Prove2me | solution 1 for LogRankBarrierSharp.c_reciprocal_minus_sign_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:00:21.660897+00:00
-- url     : https://prove2.me/submissions/9446bb0f-dd9a-4e73-b24a-d90598c73fb8

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_3e.hex_3c.Thm_LogRankBarrierSharp_even_sum_eq
import Theorems.hex_86.hex_fc.Thm_LogRankBarrierSharp_int_pow_ne_zero
import Theorems.hex_f3.hex_c8.Thm_LogRankBarrierSharp_odd_sum_eq
import Theorems.hex_b1.hex_a1.Thm_LogRankBarrierSharp_quadQuot_of_ge
import Theorems.hex_7b.hex_c4.Thm_LogRankBarrierSharp_quadQuot_step
import Theorems.hex_e4.hex_6a.Thm_LogRankBarrierSharp_sumInt_congr
import Theorems.hex_12.hex_f0.Thm_LogRankBarrierSharp_sumInt_mul_left
import Theorems.hex_53.hex_e5.Thm_LogRankBarrierSharp_sumInt_neg
import Theorems.hex_e1.hex_33.Thm_LogRankBarrierSharp_sumInt_rev

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (k : Nat) (hk : 1 ≤ k) (c : Int) (hc : c ≠ 0)
    (a : Nat → Int) (hdeg : ∀ i, 2 * k < i → a i = 0)
    (hanti : ∀ i, i ≤ 2 * k → c ^ i * a i = -(c ^ k * a (2 * k - i))) :
    ∃ q : Nat → Int,
      (∀ m, 2 * k - 1 ≤ m → q m = 0) ∧
      (∀ i : Nat, (if i < 2 then 0 else q (i - 2)) - c * q i = a i) := by
  refine ⟨quadQuot k c a, fun m hm => quadQuot_of_ge k c a m (by omega), ?_⟩
  have hck_ne : c ^ k ≠ 0 := int_pow_ne_zero hc k
  have hs0 : a 0 + c * quadQuot k c a 0 = 0 := by
    have hev := even_sum_eq k c a k (Nat.le_refl k)
    have hsub : k - k = 0 := Nat.sub_self k
    rw [hsub] at hev
    simp only [Nat.mul_zero, Nat.zero_add] at hev
    rw [hev]
    have hmul : c ^ k * sumInt (k + 1) (fun j => a (2 * j) * c ^ j) =
                -(c ^ k * sumInt (k + 1) (fun j => a (2 * j) * c ^ j)) := by
      conv => lhs; rw [sumInt_mul_left]
      have h1 : sumInt (k + 1) (fun j => c ^ k * (a (2 * j) * c ^ j)) =
                sumInt (k + 1) (fun j => -(c ^ k * (a (2 * (k - j)) * c ^ (k - j)))) := by
        apply sumInt_congr
        intro j hj
        have hanti_j := hanti (2 * (k - j)) (by omega)
        have hidx : 2 * k - 2 * (k - j) = 2 * j := by omega
        rw [hidx] at hanti_j
        have hneg : c ^ k * a (2 * j) = -(c ^ (2 * (k - j)) * a (2 * (k - j))) := by omega
        have hL : c ^ k * (a (2 * j) * c ^ j) = (c ^ k * a (2 * j)) * c ^ j := by
          rw [Int.mul_assoc]
        rw [hL, hneg, Int.neg_mul]
        congr 1
        have hexp : 2 * (k - j) + j = k + (k - j) := by omega
        calc c ^ (2 * (k - j)) * a (2 * (k - j)) * c ^ j
            = (c ^ (2 * (k - j)) * c ^ j) * a (2 * (k - j)) := by
              rw [Int.mul_assoc, Int.mul_comm (a _) (c ^ j), ← Int.mul_assoc]
          _ = c ^ (2 * (k - j) + j) * a (2 * (k - j)) := by rw [← Int.pow_add]
          _ = c ^ (k + (k - j)) * a (2 * (k - j)) := by rw [hexp]
          _ = (c ^ k * c ^ (k - j)) * a (2 * (k - j)) := by rw [Int.pow_add]
          _ = c ^ k * (a (2 * (k - j)) * c ^ (k - j)) := by
              rw [Int.mul_assoc, Int.mul_comm (c ^ (k - j)) (a _)]
      rw [h1, sumInt_neg]
      congr 1
      have hrev := sumInt_rev (fun j => c ^ k * (a (2 * j) * c ^ j)) (k + 1)
      have hsub1 : ∀ j, j < k + 1 → k + 1 - 1 - j = k - j := fun j _ => by omega
      have heq_rev : sumInt (k + 1) (fun j => c ^ k * (a (2 * (k - j)) * c ^ (k - j))) =
                     sumInt (k + 1) (fun j => c ^ k * (a (2 * (k + 1 - 1 - j)) * c ^ (k + 1 - 1 - j))) := by
        apply sumInt_congr; intro j hj; rw [hsub1 j hj]
      rw [heq_rev, hrev, ← sumInt_mul_left]
    have hzero : c ^ k * sumInt (k + 1) (fun j => a (2 * j) * c ^ j) = 0 := by omega
    cases Int.mul_eq_zero.mp hzero with
    | inl h => exact absurd h hck_ne
    | inr h => exact h
  have hs1 : a 1 + c * quadQuot k c a 1 = 0 := by
    have hodd := odd_sum_eq k hk c a (k - 1) (Nat.le_refl (k - 1))
    have hsub : k - 1 - (k - 1) = 0 := Nat.sub_self (k - 1)
    rw [hsub] at hodd
    simp only [Nat.mul_zero, Nat.zero_add] at hodd
    rw [hodd]
    have hmul : c ^ k * sumInt k (fun j => a (2 * j + 1) * c ^ j) =
                -(c ^ k * sumInt k (fun j => a (2 * j + 1) * c ^ j)) := by
      conv => lhs; rw [sumInt_mul_left]
      have h1 : sumInt k (fun j => c ^ k * (a (2 * j + 1) * c ^ j)) =
                sumInt k (fun j => -(c ^ k * (a (2 * (k - 1 - j) + 1) * c ^ (k - 1 - j)))) := by
        apply sumInt_congr
        intro j hj
        have hanti_j := hanti (2 * (k - 1 - j) + 1) (by omega)
        have hidx : 2 * k - (2 * (k - 1 - j) + 1) = 2 * j + 1 := by omega
        rw [hidx] at hanti_j
        have hneg : c ^ k * a (2 * j + 1) = -(c ^ (2 * (k - 1 - j) + 1) * a (2 * (k - 1 - j) + 1)) := by omega
        have hL : c ^ k * (a (2 * j + 1) * c ^ j) = (c ^ k * a (2 * j + 1)) * c ^ j := by
          rw [Int.mul_assoc]
        rw [hL, hneg, Int.neg_mul]
        congr 1
        have hexp : (2 * (k - 1 - j) + 1) + j = k + (k - 1 - j) := by omega
        calc c ^ (2 * (k - 1 - j) + 1) * a (2 * (k - 1 - j) + 1) * c ^ j
            = (c ^ (2 * (k - 1 - j) + 1) * c ^ j) * a (2 * (k - 1 - j) + 1) := by
              rw [Int.mul_assoc, Int.mul_comm (a _) (c ^ j), ← Int.mul_assoc]
          _ = c ^ ((2 * (k - 1 - j) + 1) + j) * a (2 * (k - 1 - j) + 1) := by rw [← Int.pow_add]
          _ = c ^ (k + (k - 1 - j)) * a (2 * (k - 1 - j) + 1) := by rw [hexp]
          _ = (c ^ k * c ^ (k - 1 - j)) * a (2 * (k - 1 - j) + 1) := by rw [Int.pow_add]
          _ = c ^ k * (a (2 * (k - 1 - j) + 1) * c ^ (k - 1 - j)) := by
              rw [Int.mul_assoc, Int.mul_comm (c ^ (k - 1 - j)) (a _)]
      rw [h1, sumInt_neg]
      congr 1
      have hrev := sumInt_rev (fun j => c ^ k * (a (2 * j + 1) * c ^ j)) k
      rw [hrev, ← sumInt_mul_left]
    have hzero : c ^ k * sumInt k (fun j => a (2 * j + 1) * c ^ j) = 0 := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq]
    cases Int.mul_eq_zero.mp hzero with
    | inl h => exact absurd h hck_ne
    | inr h => exact h
  intro i
  cases i with
  | zero =>
    simp only [Nat.zero_lt_two, ↓reduceIte]
    omega
  | succ i' =>
    cases i' with
    | zero =>
      change (if (1 : Nat) < 2 then 0 else quadQuot k c a (1 - 2)) - c * quadQuot k c a 1 = a 1
      simp only [show (1 : Nat) < 2 by omega, ↓reduceIte]
      omega
    | succ m =>
      change (if m + 2 < 2 then 0 else quadQuot k c a (m + 2 - 2)) - c * quadQuot k c a (m + 2) = a (m + 2)
      simp only [show ¬(m + 2 < 2) by omega, ↓reduceIte, show m + 2 - 2 = m by omega]
      by_cases hlt : m + 1 < 2 * k
      · rw [quadQuot_step k c a m hlt]
        omega
      · have hq1 : quadQuot k c a m = 0 := quadQuot_of_ge k c a m (by omega)
        have hq2 : quadQuot k c a (m + 2) = 0 := quadQuot_of_ge k c a (m + 2) (by omega)
        have ha0 : a (m + 2) = 0 := hdeg (m + 2) (by omega)
        rw [hq1, hq2, ha0]
        omega
