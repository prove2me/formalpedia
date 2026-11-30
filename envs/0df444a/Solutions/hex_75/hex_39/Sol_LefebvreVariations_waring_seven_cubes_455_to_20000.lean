-- Prove2me | solution 1 for LefebvreVariations.waring_seven_cubes_455_to_20000
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:42:35.638635+00:00
-- url     : https://prove2.me/submissions/e6941e51-22f2-499f-85d6-754d1cdb5f39

import Mathlib

namespace SevenCubes

/-- Bitwise OR of `S <<< d³` for `d = 0, …, c`. -/
def sh (S : ℕ) : ℕ → ℕ
  | 0 => S
  | c + 1 => sh S c ||| (S <<< ((c + 1) ^ 3))

/-- Bit `n` of `T k` is set iff `n` is a sum of at most `k` cubes of numbers `≤ 27`. -/
def T : ℕ → ℕ
  | 0 => 2 ^ 0
  | k + 1 => sh (T k) 27

theorem sh_sound (S n : ℕ) : ∀ c, (sh S c).testBit n = true →
    ∃ d, d ^ 3 ≤ n ∧ S.testBit (n - d ^ 3) = true := by
  intro c
  induction c with
  | zero => intro h; exact ⟨0, by simp, by simpa [sh] using h⟩
  | succ c ih =>
    intro h
    simp only [sh, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact ih h
    · exact ⟨c + 1, h.1, h.2⟩

theorem T_sound : ∀ k n, (T k).testBit n = true →
    ∃ l : List ℕ, l.length ≤ k ∧ (l.map (· ^ 3)).sum = n := by
  intro k
  induction k with
  | zero =>
    intro n h
    simp only [T, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨[], by simp, by simp [h]⟩
  | succ k ih =>
    intro n h
    obtain ⟨d, hd, hf⟩ := sh_sound _ _ _ h
    obtain ⟨l, hl, hs⟩ := ih _ hf
    refine ⟨d :: l, by simp; omega, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [hs]; omega

theorem T_check : (T 7 >>> 455) % 2 ^ 19546 == 2 ^ 19546 - 1 := by decide +kernel

theorem T_bit (n : ℕ) (h1 : 455 ≤ n) (h2 : n ≤ 20000) : (T 7).testBit n = true := by
  have h := congrArg (fun x => x.testBit (n - 455)) (beq_iff_eq.mp T_check)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at h
  rw [show 455 + (n - 455) = n by omega] at h
  have hlt : n - 455 < 19546 := by omega
  simpa [hlt] using h

end SevenCubes

theorem solution :
    ∀ n : ℕ, 455 ≤ n → n ≤ 20000 →
      ∃ (s : ℕ) (_ : s ≤ 7) (a : Fin s → ℕ), n = ∑ i, (a i) ^ 3 := by
  intro n h1 h2
  obtain ⟨l, hl, hs⟩ := SevenCubes.T_sound _ _ (SevenCubes.T_bit n h1 h2)
  refine ⟨l.length, hl, l.get, ?_⟩
  rw [← hs, ← List.sum_ofFn]
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl
