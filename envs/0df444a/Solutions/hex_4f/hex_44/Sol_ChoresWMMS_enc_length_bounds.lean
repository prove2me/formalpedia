-- Prove2me | solution 1 for ChoresWMMS.enc_length_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:11:48.0197+00:00
-- url     : https://prove2.me/submissions/5e94175c-d527-4e80-a5f0-96cbecfeca18

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

open ChoresWMMS ChoresWMMS.RatInstance

namespace ELN

theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem encNat_length (a : ℕ) : (encNat a).length = 2 * Nat.size a + 1 := by
  unfold encNat
  rw [List.length_append, ← Nat.size_eq_bits_len]
  generalize Nat.bits a = l
  induction l with
  | nil => simp
  | cons x r ih => simp [List.flatMap_cons] at ih ⊢; omega

theorem encRat_length (q : ℚ) :
    (encRat q).length = 2 * (Nat.size q.num.natAbs + Nat.size q.den) + 3 := by
  unfold encRat
  simp only [List.length_cons, List.length_append, encNat_length]
  ring

theorem num_mul_le (p q : ℚ) : (p * q).num.natAbs ≤ p.num.natAbs * q.num.natAbs := by
  have h := Rat.num_mul_num_eq_num_mul_gcd p q
  have hg : 0 < (p.num.natAbs * q.num.natAbs).gcd (p.den * q.den) :=
    Nat.gcd_pos_of_pos_right _ (Nat.mul_pos p.den_pos q.den_pos)
  have h2 := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h2
  rw [h2]
  exact Nat.le_mul_of_pos_right _ hg

theorem den_mul_le (p q : ℚ) : (p * q).den ≤ p.den * q.den :=
  Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd p q)

end ELN

open ELN

theorem solution :
    (∀ a : ℕ, (encNat a).length = 2 * Nat.size a + 1) ∧
    (∀ q : ℚ, (encRat q).length = 2 * (Nat.size q.num.natAbs + Nat.size q.den) + 3) ∧
    (∀ p q : ℚ, (encRat (p * q)).length ≤ (encRat p).length + (encRat q).length) := by
  refine ⟨encNat_length, encRat_length, fun p q => ?_⟩
  rw [encRat_length, encRat_length, encRat_length]
  have h1 : Nat.size (p * q).num.natAbs ≤ Nat.size p.num.natAbs + Nat.size q.num.natAbs :=
    le_trans (Nat.size_le_size (num_mul_le p q)) (size_mul_le _ _)
  have h2 : Nat.size (p * q).den ≤ Nat.size p.den + Nat.size q.den :=
    le_trans (Nat.size_le_size (den_mul_le p q)) (size_mul_le _ _)
  omega
