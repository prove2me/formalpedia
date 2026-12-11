-- Prove2me | solution 2 for ParityEntropyCodeV3.walsh_add_pow2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:02:00.294969+00:00
-- url     : https://prove2.me/submissions/ebcade06-ab12-409b-a1f1-a674f4dd43fe

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
open ParityEntropyCodeV3

theorem spin_aux (x c n j : Nat) (hj : j < n) : spinBit (x + 2 ^ n * c) j = spinBit x j := by
  obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - j - 1, by omega⟩
  have h : (x + 2 ^ (j + 1 + d) * c) >>> j = x >>> j + 2 * (2 ^ d * c) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have : 2 ^ (j + 1 + d) * c = 2 ^ j * (2 * (2 ^ d * c)) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by positivity)]
  unfold spinBit
  rw [h]
  have : (x >>> j + 2 * (2 ^ d * c)) % 2 = (x >>> j) % 2 := by omega
  rw [this]

theorem walsh_aux (n S x c : Nat) : walsh n S (x + 2 ^ n * c) = walsh n S x := by
  induction n generalizing c with
  | zero => simp [walsh]
  | succ m ih =>
    have e : x + 2 ^ (m + 1) * c = x + 2 ^ m * (2 * c) := by ring
    have e2 : x + 2 ^ (m + 1) * c = x + 2 ^ (m + 1) * c := rfl
    have hs := spin_aux x c (m+1) m (by omega)
    simp only [walsh]
    rw [e, ih]
    rw [e] at hs
    rw [hs]

theorem solution (n S x : Nat) :
    walsh n S (x + 2 ^ n) = walsh n S x := by
  simpa using walsh_aux n S x 1
