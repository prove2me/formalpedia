-- Prove2me | solution 1 for JwsEd448Enc.encodePoint_final_octet
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:40:22.000422+00:00
-- url     : https://prove2.me/submissions/9d7845a9-542c-4f22-a311-a039b0cc4a58

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

set_option exponentiation.threshold 2000

namespace JwsEd448Enc

theorem aux_length_leBytes : ∀ (k n : ℕ), (leBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [leBytes, aux_length_leBytes k]

theorem aux_leValue_leBytes : ∀ (k n : ℕ), leValue (leBytes k n) = n % 256 ^ k
  | 0, n => by rw [Nat.pow_zero, Nat.mod_one]; rfl
  | k + 1, n => by
      simp only [leBytes, leValue, aux_leValue_leBytes k]
      have : byteOf (n % 256) = Fin.ofNat 256 (n % 256) := rfl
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

theorem aux_getElem_leBytes : ∀ (k i n : ℕ), i < k →
    (leBytes k n)[i]? = some (byteOf (n / 256 ^ i % 256))
  | 0, i, n, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, n, _ => by simp [leBytes]
  | k + 1, i + 1, n, h => by
      have ih := aux_getElem_leBytes k i (n / 256) (by omega)
      have e : leBytes (k + 1) n = byteOf (n % 256) :: leBytes k (n / 256) := rfl
      rw [e, List.getElem?_cons_succ, ih, Nat.div_div_eq_div_mul, ← pow_succ']

theorem aux_p_lt : p < 2 ^ 448 := by unfold p; norm_num
theorem aux_p_odd : p % 2 = 1 := by unfold p; norm_num
theorem aux_L_lt : L < 2 ^ 446 := by unfold L; norm_num

theorem aux_byteOf_val (n : ℕ) : (byteOf n).val = n % 256 := by simp [byteOf, Fin.ofNat]

theorem aux_encodePoint_val {x y : ℕ} (hy : y < p) :
    y + 2 ^ 455 * (x % 2) < 2 ^ 456 := by
  have := aux_p_lt
  have h2 : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have : 2 ^ 455 * (x % 2) ≤ 2 ^ 455 * 1 := Nat.mul_le_mul_left _ (by omega)
  have : (2:ℕ) ^ 448 < 2 ^ 455 := by norm_num
  have : (2:ℕ) ^ 456 = 2 ^ 455 + 2 ^ 455 := by norm_num
  omega

theorem aux_leBytes57 (n : ℕ) (h : n < 2 ^ 456) : leValue (leBytes 57 n) = n := by
  rw [aux_leValue_leBytes]
  exact Nat.mod_eq_of_lt (by norm_num; exact h)

theorem aux_mod455 {x y : ℕ} (hy : y < p) :
    (y + 2 ^ 455 * (x % 2)) % 2 ^ 455 = y ∧ (y + 2 ^ 455 * (x % 2)) / 2 ^ 455 = x % 2 := by
  have h448 := aux_p_lt
  have hy455 : y < 2 ^ 455 := lt_of_lt_of_le (by omega) (by norm_num : 2 ^ 448 ≤ 2 ^ 455)
  constructor
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hy455
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy455]; simp

theorem aux_leValue_lt : ∀ (s : List Byte), leValue s < 256 ^ s.length
  | [] => by simp [leValue]
  | b :: bs => by
      have := aux_leValue_lt bs
      have hb := b.isLt
      simp only [leValue, List.length_cons, pow_succ']
      nlinarith

theorem aux_main_encodePoint_length (x y : ℕ) : (encodePoint x y).length = 57 := by
  simp [encodePoint, aux_length_leBytes]

theorem aux_main_splitPoint_encodePoint (x y : ℕ) (hy : y < p) :
    splitPoint (encodePoint x y) = some (y, x % 2) := by
  have hv := aux_leBytes57 _ (aux_encodePoint_val (x := x) hy)
  have hm := aux_mod455 (x := x) hy
  unfold splitPoint encodePoint
  rw [if_pos (by simp [aux_length_leBytes]), hv, hm.1, hm.2, if_pos hy]

theorem aux_main_encodePoint_final_octet (x y : ℕ) (hy : y < p) :
    (encodePoint x y).getLast? = some (byteOf (128 * (x % 2))) ∧
    leValue ((encodePoint x y).take 56) = y := by
  have h448 := aux_p_lt
  have hyM : y < 256 ^ 56 := by
    have : (256:ℕ) ^ 56 = 2 ^ 448 := by norm_num
    omega
  have hb : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h455 : (2:ℕ) ^ 455 = 256 ^ 56 * 128 := by norm_num
  constructor
  · unfold encodePoint
    rw [aux_getLast_leBytes 56, h455]
    have : (y + 256 ^ 56 * 128 * (x % 2)) / 256 ^ 56 = 128 * (x % 2) := by
      rw [mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hyM]; simp
    rw [this]
    congr 1
    apply Fin.ext
    simp only [aux_byteOf_val]
    omega
  · unfold encodePoint
    rw [aux_take_leBytes 56, aux_leValue_leBytes, h455, mul_assoc, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hyM

theorem aux_main_encodePoint_injective (x y x' y' : ℕ) (hy : y < p) (hy' : y' < p)
    (e : encodePoint x y = encodePoint x' y') : y = y' ∧ x % 2 = x' % 2 := by
  have h1 := aux_main_splitPoint_encodePoint x y hy
  have h2 := aux_main_splitPoint_encodePoint x' y' hy'
  rw [e, h2] at h1
  simp at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

theorem aux_main_splitPoint_noncanonical (n : ℕ) (h1 : p ≤ n % 2 ^ 455) (h2 : n < 2 ^ 456) :
    splitPoint (leBytes 57 n) = none := by
  unfold splitPoint
  rw [if_pos (by simp [aux_length_leBytes]), aux_leBytes57 n h2, if_neg (by omega)]

theorem aux_main_parity_of_negation (x : ℕ) (h0 : 0 < x) (h1 : x < p) : (p - x) % 2 ≠ x % 2 := by
  have _ := h0
  have := aux_p_odd
  omega

theorem aux_main_decodeScalar_encodeScalar (S : ℕ) (h : S < L) : decodeScalar (encodeScalar S) = some S := by
  have h446 := aux_L_lt
  have hlt : S < 2 ^ 456 := lt_trans h (lt_trans h446 (by norm_num))
  unfold decodeScalar encodeScalar
  rw [aux_leBytes57 S hlt, if_pos ⟨by simp [aux_length_leBytes], h⟩]

theorem aux_main_decodeScalar_noncanonical (S : ℕ) (h1 : L ≤ S) (h2 : S < 2 ^ 456) :
    decodeScalar (encodeScalar S) = none := by
  unfold decodeScalar encodeScalar
  rw [aux_leBytes57 S h2, if_neg (by omega)]

theorem aux_main_encodeScalar_top_bits (S : ℕ) (h : S < L) :
    (encodeScalar S).getLast? = some 0 ∧ ∃ b, (encodeScalar S)[55]? = some b ∧ b.val < 64 := by
  have h446 := aux_L_lt
  have hS : S < 2 ^ 446 := lt_trans h h446
  unfold encodeScalar
  constructor
  · rw [aux_getLast_leBytes 56]
    have : S / 256 ^ 56 = 0 := Nat.div_eq_of_lt (lt_trans hS (by norm_num))
    rw [this]; rfl
  · have hi : 55 < 57 := by norm_num
    refine ⟨byteOf (S / 256 ^ 55 % 256), aux_getElem_leBytes 57 55 S hi, ?_⟩
    rw [aux_byteOf_val]
    have : S / 256 ^ 55 < 64 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      exact lt_of_lt_of_le hS (by norm_num)
    omega

theorem aux_main_sigBytes_length (x y S : ℕ) : (sigBytes x y S).length = 114 := by
  simp [sigBytes, encodePoint, encodeScalar, aux_length_leBytes]

theorem aux_main_parseSig_sigBytes (x y S : ℕ) (hy : y < p) (hS : S < L) :
    parseSig (sigBytes x y S) = some ((y, x % 2), S) := by
  have hl : (encodePoint x y).length = 57 := aux_main_encodePoint_length x y
  unfold parseSig sigBytes
  rw [if_pos (by simp [hl, encodeScalar, aux_length_leBytes]), List.take_left' hl,
    List.drop_left' hl, aux_main_splitPoint_encodePoint x y hy, aux_main_decodeScalar_encodeScalar S hS]
  rfl

theorem aux_main_parseSig_rejects_large_S (x y S : ℕ) (hy : y < p) (h1 : L ≤ S) (h2 : S < 2 ^ 456) :
    parseSig (sigBytes x y S) = none := by
  have hl : (encodePoint x y).length = 57 := aux_main_encodePoint_length x y
  unfold parseSig sigBytes
  rw [if_pos (by simp [hl, encodeScalar, aux_length_leBytes]), List.take_left' hl,
    List.drop_left' hl, aux_main_splitPoint_encodePoint x y hy, aux_main_decodeScalar_noncanonical S h1 h2]
  rfl

theorem aux_main_parameters : 2 ^ 445 < L ∧ L < 2 ^ 446 ∧ 2 ^ 447 < p ∧ p < 2 ^ 448 ∧ p % 2 = 1 := by
  unfold L p
  norm_num

end JwsEd448Enc

open JwsEd448Enc

theorem solution (x y : ℕ) (hy : y < p) :
    (encodePoint x y).getLast? = some (byteOf (128 * (x % 2))) ∧
    leValue ((encodePoint x y).take 56) = y :=
  JwsEd448Enc.aux_main_encodePoint_final_octet  x y hy
