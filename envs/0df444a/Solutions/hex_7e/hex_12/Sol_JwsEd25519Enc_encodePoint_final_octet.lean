-- Prove2me | solution 1 for JwsEd25519Enc.encodePoint_final_octet
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:17:23.351377+00:00
-- url     : https://prove2.me/submissions/3472330c-40be-41a7-9c18-38456c306e46

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

set_option exponentiation.threshold 2000

namespace JwsEd25519Enc

theorem aux_length_leBytes : ∀ (k n : ℕ), (leBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [leBytes, aux_length_leBytes k]

theorem aux_leValue_leBytes : ∀ (k n : ℕ), leValue (leBytes k n) = n % 256 ^ k
  | 0, n => by rw [Nat.pow_zero, Nat.mod_one]; rfl
  | k + 1, n => by
      simp only [leBytes, leValue, aux_leValue_leBytes k]
      have hv : (byteOf (n % 256)).val = n % 256 := by simp [byteOf, Fin.ofNat]
      rw [hv, pow_succ', Nat.mod_mul]

theorem aux_take_leBytes : ∀ (k n : ℕ), (leBytes (k + 1) n).take k = leBytes k n
  | 0, _ => rfl
  | k + 1, n => by
      have h : leBytes (k + 2) n = byteOf (n % 256) :: leBytes (k + 1) (n / 256) := rfl
      rw [h, List.take_succ_cons, aux_take_leBytes k (n / 256)]
      rfl

theorem aux_getLast_leBytes : ∀ (k n : ℕ),
    (leBytes (k + 1) n).getLast? = some (byteOf (n / 256 ^ k % 256))
  | 0, n => by simp [leBytes]
  | k + 1, n => by
      have h : leBytes (k + 2) n = byteOf (n % 256) :: leBytes (k + 1) (n / 256) := rfl
      rw [h, List.getLast?_cons, aux_getLast_leBytes k (n / 256)]
      simp only [Option.getD_some]
      rw [Nat.div_div_eq_div_mul, ← pow_succ']

theorem aux_p_lt : p < 2 ^ 255 := by unfold p; norm_num
theorem aux_p_odd : p % 2 = 1 := by unfold p; norm_num
theorem aux_L_lt : L < 2 ^ 253 := by unfold L; norm_num

theorem aux_byteOf_val (n : ℕ) : (byteOf n).val = n % 256 := by simp [byteOf, Fin.ofNat]

theorem aux_encodePoint_val {x y : ℕ} (hy : y < p) :
    y + 2 ^ 255 * (x % 2) < 2 ^ 256 := by
  have := aux_p_lt
  have h2 : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have : 2 ^ 255 * (x % 2) ≤ 2 ^ 255 * 1 := Nat.mul_le_mul_left _ (by omega)
  have : (2:ℕ) ^ 256 = 2 ^ 255 + 2 ^ 255 := by norm_num
  omega

theorem aux_leBytes32 (n : ℕ) (h : n < 2 ^ 256) : leValue (leBytes 32 n) = n := by
  rw [aux_leValue_leBytes]
  exact Nat.mod_eq_of_lt (by norm_num; exact h)

theorem aux_mod255 {x y : ℕ} (hy : y < p) :
    (y + 2 ^ 255 * (x % 2)) % 2 ^ 255 = y ∧ (y + 2 ^ 255 * (x % 2)) / 2 ^ 255 = x % 2 := by
  have h255 := aux_p_lt
  constructor
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega)]; simp

theorem aux_main_encodePoint_length (x y : ℕ) : (encodePoint x y).length = 32 := by
  simp [encodePoint, aux_length_leBytes]

theorem aux_main_splitPoint_encodePoint (x y : ℕ) (hy : y < p) :
    splitPoint (encodePoint x y) = some (y, x % 2) := by
  have hv := aux_leBytes32 _ (aux_encodePoint_val (x := x) hy)
  have hm := aux_mod255 (x := x) hy
  unfold splitPoint encodePoint
  rw [if_pos (by simp [aux_length_leBytes]), hv, hm.1, hm.2, if_pos hy]

theorem aux_main_encodePoint_final_octet (x y : ℕ) (hy : y < p) :
    (encodePoint x y).getLast? = some (byteOf (y / 2 ^ 248 + 128 * (x % 2))) ∧
    y / 2 ^ 248 < 128 ∧ leValue ((encodePoint x y).take 31) = y % 2 ^ 248 := by
  have h255 := aux_p_lt
  have hb : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h248 : (256:ℕ) ^ 31 = 2 ^ 248 := by norm_num
  have h255' : (2:ℕ) ^ 255 = 2 ^ 248 * 128 := by norm_num
  have hyd : y / 2 ^ 248 < 128 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : (2:ℕ) ^ 248 * 128 = 2 ^ 255 := by norm_num
    omega
  refine ⟨?_, hyd, ?_⟩
  · unfold encodePoint
    rw [aux_getLast_leBytes 31, h248, h255']
    have : (y + 2 ^ 248 * 128 * (x % 2)) / 2 ^ 248 = y / 2 ^ 248 + 128 * (x % 2) := by
      rw [mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    rw [this]
    congr 1
    apply Fin.ext
    simp only [aux_byteOf_val]
    omega
  · unfold encodePoint
    rw [aux_take_leBytes 31, aux_leValue_leBytes, h248, h255', mul_assoc,
      Nat.add_mul_mod_self_left]

theorem aux_main_encodePoint_injective (x y x' y' : ℕ) (hy : y < p) (hy' : y' < p)
    (e : encodePoint x y = encodePoint x' y') : y = y' ∧ x % 2 = x' % 2 := by
  have h1 := aux_main_splitPoint_encodePoint x y hy
  have h2 := aux_main_splitPoint_encodePoint x' y' hy'
  rw [e, h2] at h1
  simp at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

theorem aux_main_splitPoint_noncanonical (n : ℕ) (h1 : p ≤ n % 2 ^ 255) (h2 : n < 2 ^ 256) :
    splitPoint (leBytes 32 n) = none := by
  unfold splitPoint
  rw [if_pos (by simp [aux_length_leBytes]), aux_leBytes32 n h2, if_neg (by omega)]

theorem aux_main_parity_of_negation (x : ℕ) (h0 : 0 < x) (h1 : x < p) : (p - x) % 2 ≠ x % 2 := by
  have _ := h0
  have := aux_p_odd
  omega

theorem aux_main_decodeScalar_encodeScalar (S : ℕ) (h : S < L) :
    decodeScalar (encodeScalar S) = some S := by
  have h253 := aux_L_lt
  have hlt : S < 2 ^ 256 := lt_trans h (lt_trans h253 (by norm_num))
  unfold decodeScalar encodeScalar
  rw [aux_leBytes32 S hlt, if_pos ⟨by simp [aux_length_leBytes], h⟩]

theorem aux_main_decodeScalar_noncanonical (S : ℕ) (h1 : L ≤ S) (h2 : S < 2 ^ 256) :
    decodeScalar (encodeScalar S) = none := by
  unfold decodeScalar encodeScalar
  rw [aux_leBytes32 S h2, if_neg (by omega)]

theorem aux_main_encodeScalar_top_bits (S : ℕ) (h : S < L) :
    ∃ b : Byte, (encodeScalar S).getLast? = some b ∧ b.val < 32 := by
  have h253 := aux_L_lt
  have hS : S < 2 ^ 253 := lt_trans h h253
  unfold encodeScalar
  refine ⟨byteOf (S / 256 ^ 31 % 256), aux_getLast_leBytes 31 S, ?_⟩
  rw [aux_byteOf_val]
  have : S / 256 ^ 31 < 32 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le hS (by norm_num)
  omega

theorem aux_main_sigBytes_length (x y S : ℕ) : (sigBytes x y S).length = 64 := by
  simp [sigBytes, encodePoint, encodeScalar, aux_length_leBytes]

theorem aux_main_parseSig_sigBytes (x y S : ℕ) (hy : y < p) (hS : S < L) :
    parseSig (sigBytes x y S) = some ((y, x % 2), S) := by
  have hl : (encodePoint x y).length = 32 := aux_main_encodePoint_length x y
  unfold parseSig sigBytes
  rw [if_pos (by simp [hl, encodeScalar, aux_length_leBytes]), List.take_left' hl,
    List.drop_left' hl, aux_main_splitPoint_encodePoint x y hy,
    aux_main_decodeScalar_encodeScalar S hS]
  rfl

theorem aux_main_parseSig_rejects_large_S (x y S : ℕ) (hy : y < p) (h1 : L ≤ S)
    (h2 : S < 2 ^ 256) : parseSig (sigBytes x y S) = none := by
  have hl : (encodePoint x y).length = 32 := aux_main_encodePoint_length x y
  unfold parseSig sigBytes
  rw [if_pos (by simp [hl, encodeScalar, aux_length_leBytes]), List.take_left' hl,
    List.drop_left' hl, aux_main_splitPoint_encodePoint x y hy,
    aux_main_decodeScalar_noncanonical S h1 h2]
  rfl

theorem aux_main_parameters :
    2 ^ 252 < L ∧ L < 2 ^ 253 ∧ 2 ^ 254 < p ∧ p < 2 ^ 255 ∧ p % 2 = 1 := by
  unfold L p
  norm_num

end JwsEd25519Enc

open JwsEd25519Enc

theorem solution (x y : ℕ) (hy : y < p) :
    (encodePoint x y).getLast? = some (byteOf (y / 2 ^ 248 + 128 * (x % 2))) ∧
    y / 2 ^ 248 < 128 ∧ leValue ((encodePoint x y).take 31) = y % 2 ^ 248 :=
  JwsEd25519Enc.aux_main_encodePoint_final_octet x y hy
