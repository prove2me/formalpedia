-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:47.877297+00:00
-- url     : https://prove2.me/submissions/d4f57ffc-88a1-4682-a731-80e2281e7f0a

import Theorems.hex_1d.hex_28.Thm_IPPComplexities_Unconditional_Diag_w_compile
import Theorems.hex_cd.hex_87.Thm_IPPComplexities_Unconditional_Diag_imp_to_w
import Theorems.hex_5b.hex_b2.Thm_IPPComplexities_Unconditional_Diag_alg_program
namespace IPPComplexities.Unconditional.Diag
namespace GM
lemma arith (C1 C2 a n E s t : ℕ) (ha : 1 ≤ a) (hE : E = 2 ^ 2 ^ (a * (n + 1)))
    (hs : s ≤ C1 * (t + n + 1) ^ 2) (ht : t ≤ C2 * (E + 1)) :
    s ≤ 2 ^ 2 ^ ((a + (C1 * (2 * C2 + 1) ^ 2) + 1) * (n + 1)) := by
  set K := C1 * (2 * C2 + 1) ^ 2 with hK
  have hE1 : n + 1 ≤ E := by
    rw [hE]
    refine le_of_lt ?_
    calc n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (a * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ 2 ^ 2 ^ (a * (n + 1)) := (Nat.lt_two_pow_self).le
  have hE2 : 1 ≤ E := le_trans (by omega) hE1
  have h1 : t + n + 1 ≤ (2 * C2 + 1) * E := by nlinarith
  have h2 : s ≤ K * E ^ 2 := by
    calc s ≤ C1 * (t + n + 1) ^ 2 := hs
      _ ≤ C1 * ((2 * C2 + 1) * E) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = K * E ^ 2 := by rw [hK]; ring
  have hK2 : K < 2 ^ K := Nat.lt_two_pow_self
  have h3 : K * E ^ 2 ≤ 2 ^ (K + 2 * 2 ^ (a * (n + 1))) := by
    rw [pow_add, hE, ← pow_mul, mul_comm (2 ^ (a * (n + 1))) 2]
    exact Nat.mul_le_mul_right _ hK2.le
  have h4 : K + 2 * 2 ^ (a * (n + 1)) ≤ 2 ^ ((a + K + 1) * (n + 1)) := by
    have e1 : (a + K + 1) * (n + 1) = a * (n + 1) + (K + 1) * (n + 1) := by ring
    rw [e1, pow_add]
    have hA : 1 ≤ 2 ^ (a * (n + 1)) := Nat.one_le_two_pow
    have hB : K + 2 ≤ 2 ^ ((K + 1) * (n + 1)) := by
      calc K + 2 ≤ 2 ^ (K + 1) := by
            have := Nat.lt_two_pow_self (n := K + 1); omega
        _ ≤ 2 ^ ((K + 1) * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    nlinarith
  calc s ≤ K * E ^ 2 := h2
    _ ≤ 2 ^ (K + 2 * 2 ^ (a * (n + 1))) := h3
    _ ≤ 2 ^ 2 ^ ((a + K + 1) * (n + 1)) := Nat.pow_le_pow_right (by norm_num) h4
end GM
theorem _root_.solution : ∃ (M : Decider) (C : ℕ), 0 < C ∧
    DecidesWithin M LH (fun n => 2 ^ (2 ^ (C * (n + 1)))) := by
  obtain ⟨p, a0, hp⟩ := alg_program
  obtain ⟨q, C2, hq⟩ := imp_to_w p
  obtain ⟨M, C1, hC1, hM⟩ := w_compile q
  set a := max a0 1 with ha
  refine ⟨M, a + C1 * (2 * C2 + 1) ^ 2 + 1, by omega, ?_⟩
  intro w
  obtain ⟨c, i, t, hW, hc0, ht⟩ := hq w
  obtain ⟨s, hs, hstop⟩ := hM w c i t hW
  refine ⟨s, decide (c 0 ≠ 0), ?_, hstop, ?_⟩
  · have hcost : p.cost ((fun _ => 0), w) ≤ 2 ^ 2 ^ (a * (w.length + 1)) :=
      (hp w).2.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_left _ _))))
    exact GM.arith C1 C2 a w.length _ s t (le_max_right _ _) rfl hs
      (ht.trans (Nat.mul_le_mul_left _ (by omega)))
  · simp only [decide_eq_true_eq, hc0]
    rw [(hp w).1]
    rfl
end IPPComplexities.Unconditional.Diag
