-- Prove2me | solution 1 for PopRAM.lemma_6_invariant
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:27:15.902129+00:00
-- url     : https://prove2.me/submissions/5fa18c7d-9f90-490d-a9aa-d38e686e24a9

import Mathlib
import Definitions.hex_99.hex_d9.Def_PopRAM_Greedy


open PopRAM

theorem greedyZ_eq (A w : ℕ) (hA : A < 2 ^ (w - 1)) :
    ∀ j, j ≤ w - 1 → greedyZ A w j = A / 2 ^ (w - 1 - j) * 2 ^ (w - 1 - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [greedyZ, Nat.div_eq_of_lt hA]
  | succ j ih =>
    intro hj
    rw [greedyZ, ih (by omega)]
    have e1 : w - 1 - j = (w - 2 - j) + 1 := by omega
    have e2 : w - 1 - (j + 1) = w - 2 - j := by omega
    simp only [e1, e2]
    set l := w - 2 - j
    have hpos : 0 < 2 ^ l := by positivity
    have hq : A / 2 ^ (l + 1) = A / 2 ^ l / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hq]
    set q := A / 2 ^ l
    have hz : q / 2 * 2 ^ (l + 1) = q / 2 * 2 * 2 ^ l := by ring
    rw [hz]
    have hsplit : q / 2 * 2 * 2 ^ l + 2 ^ l = (q / 2 * 2 + 1) * 2 ^ l := by ring
    rw [hsplit]
    have hiff : (q / 2 * 2 + 1) * 2 ^ l ≤ A ↔ q / 2 * 2 + 1 ≤ q :=
      (Nat.le_div_iff_mul_le hpos).symm
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have hq2 : q / 2 * 2 = q := by omega
      rw [if_neg (by rw [hiff]; omega), hq2]
    · have hq2 : q / 2 * 2 + 1 = q := by omega
      rw [if_pos (by rw [hiff]; omega), hq2]

theorem solution (w A : ℕ) (hw : 2 ≤ w) (hA : A < 2 ^ (w - 1)) :
    (∀ ℓ ≤ w - 2, greedyZ A w (w - 2 - ℓ) ≤ A ∧ A < greedyZ A w (w - 2 - ℓ) + 2 ^ (ℓ + 1)) ∧
    greedyZ A w (w - 1) = A ∧
    (∀ ℓ < w, (BitVec.ofNat w A).getLsbD ℓ = (if ℓ ≤ w - 2 then greedyBit A w ℓ else false)) ∧
    (BitVec.ofNat w A).toInt = A := by
  have hZ : ∀ ℓ ≤ w - 2, greedyZ A w (w - 2 - ℓ) = A / 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := by
    intro ℓ hℓ
    rw [greedyZ_eq A w hA _ (by omega)]
    have : w - 1 - (w - 2 - ℓ) = ℓ + 1 := by omega
    rw [this]
  have hAw : A < 2 ^ w := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    rw [hZ ℓ hℓ]
    have h1 := Nat.div_add_mod' A (2 ^ (ℓ + 1))
    have h2 := Nat.mod_lt A (show 0 < 2 ^ (ℓ + 1) by positivity)
    constructor
    · exact Nat.div_mul_le_self _ _
    · omega
  · rw [greedyZ_eq A w hA _ le_rfl]
    simp
  · intro ℓ hℓ
    rw [BitVec.getLsbD_ofNat]
    simp only [hℓ, decide_true, Bool.true_and]
    split_ifs with h
    · rw [greedyBit, hZ ℓ h, Nat.testBit_eq_decide_div_mod_eq]
      have hpos : 0 < 2 ^ ℓ := by positivity
      have hq : A / 2 ^ (ℓ + 1) = A / 2 ^ ℓ / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hq]
      have hz : A / 2 ^ ℓ / 2 * 2 ^ (ℓ + 1) + 2 ^ ℓ = (A / 2 ^ ℓ / 2 * 2 + 1) * 2 ^ ℓ := by ring
      rw [hz]
      have hiff : (A / 2 ^ ℓ / 2 * 2 + 1) * 2 ^ ℓ ≤ A ↔ A / 2 ^ ℓ / 2 * 2 + 1 ≤ A / 2 ^ ℓ :=
        (Nat.le_div_iff_mul_le hpos).symm
      rw [decide_eq_decide, hiff]
      omega
    · have : ℓ = w - 1 := by omega
      subst this
      exact Nat.testBit_eq_false_of_lt hA
  · have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAw]
    omega
