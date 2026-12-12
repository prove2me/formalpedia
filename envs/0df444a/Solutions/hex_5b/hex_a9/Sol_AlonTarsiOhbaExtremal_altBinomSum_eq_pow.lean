-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.altBinomSum_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:51:25.104531+00:00
-- url     : https://prove2.me/submissions/69077628-67fd-4971-8b58-5b002606ff7c

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_34.hex_b8.Thm_AlonTarsiOhbaExtremal_binom_eq_zero_of_lt
import Theorems.hex_4a.hex_94.Thm_AlonTarsiOhbaExtremal_foldl_mul_left
import Theorems.hex_5a.hex_c7.Thm_AlonTarsiOhbaExtremal_foldl_range_shift
import Theorems.hex_e3.hex_f9.Thm_AlonTarsiOhbaExtremal_foldl_sum_add
import Theorems.hex_1c.hex_48.Thm_AlonTarsiOhbaExtremal_range_succ_foldl

open AlonTarsiOhbaExtremal

theorem solution (p : Nat) (u v : Int) :
    altBinomSum p u v = (u - v) ^ p := by
  unfold altBinomSum
  induction p with
  | zero =>
    simp [binom]
  | succ p ih =>
    rw [foldl_range_shift]
    have h0 : (-1 : Int) ^ 0 * (binom (p + 1) 0 : Int) * u ^ (p + 1 - 0) * v ^ 0 = u * (u ^ p) := by
      simp [binom, Int.pow_succ, Int.mul_comm]
    rw [h0]
    have hsplit : (List.range (p + 1)).foldl
        (fun acc x => acc + (-1 : Int) ^ (x + 1) * (binom (p + 1) (x + 1) : Int) * u ^ (p + 1 - (x + 1)) * v ^ (x + 1)) 0
        = (List.range (p + 1)).foldl
            (fun acc x => acc + (
              ((-v) * ((-1 : Int) ^ x * (binom p x : Int) * u ^ (p - x) * v ^ x)) +
              (u * ((-1 : Int) ^ (x + 1) * (binom p (x + 1) : Int) * u ^ (p - (x + 1)) * v ^ (x + 1)))
            )) 0 := by
      congr 1
      funext acc x
      congr 1
      have hpas : (binom (p + 1) (x + 1) : Int) = (binom p x : Int) + (binom p (x + 1) : Int) := by
        simp only [binom]
        omega
      rw [hpas]
      have hsub1 : p + 1 - (x + 1) = p - x := by omega
      rw [hsub1]
      have hterm1 : (-1 : Int) ^ (x + 1) * (binom p x : Int) * u ^ (p - x) * v ^ (x + 1)
          = (-v) * ((-1 : Int) ^ x * (binom p x : Int) * u ^ (p - x) * v ^ x) := by
        rw [Int.pow_succ (-1) x, Int.pow_succ v x]
        rw [Int.neg_mul, Int.mul_neg, Int.mul_one, Int.neg_mul, Int.neg_mul, Int.neg_mul]
        congr 1
        rw [Int.mul_comm v, Int.mul_assoc ((-1 : Int) ^ x * (binom p x : Int) * u ^ (p - x)) (v ^ x) v]
      have hterm2 : (-1 : Int) ^ (x + 1) * (binom p (x + 1) : Int) * u ^ (p - x) * v ^ (x + 1)
          = u * ((-1 : Int) ^ (x + 1) * (binom p (x + 1) : Int) * u ^ (p - (x + 1)) * v ^ (x + 1)) := by
        cases Nat.decLe (x + 1) p with
        | isTrue hle =>
          have hp_eq : p - x = (p - (x + 1)) + 1 := by omega
          rw [hp_eq, Int.pow_succ u (p - (x + 1)), Int.mul_comm (u ^ (p - (x + 1))) u]
          rw [← Int.mul_assoc ((-1 : Int) ^ (x + 1) * (binom p (x + 1) : Int)) u,
              Int.mul_comm ((-1 : Int) ^ (x + 1) * (binom p (x + 1) : Int)) u,
              Int.mul_assoc u, Int.mul_assoc u]
        | isFalse hgt =>
          have hcz : binom p (x + 1) = 0 := binom_eq_zero_of_lt p (x + 1) (by omega)
          simp [hcz]
      rw [Int.mul_add, Int.add_mul, Int.add_mul, hterm1, hterm2]
    rw [hsplit, foldl_sum_add, foldl_mul_left, foldl_mul_left, ih]
    have hshift2 : u * u ^ p + u * (List.range (p + 1)).foldl
        (fun acc x => acc + (-1 : Int) ^ (x + 1) * (binom p (x + 1) : Int) * u ^ (p - (x + 1)) * v ^ (x + 1)) 0
        = u * (u - v) ^ p := by
      have hlast : (-1 : Int) ^ (p + 1) * (binom p (p + 1) : Int) * u ^ (p - (p + 1)) * v ^ (p + 1) = 0 := by
        have hcz : binom p (p + 1) = 0 := binom_eq_zero_of_lt p (p + 1) (by omega)
        simp [hcz]
      rw [range_succ_foldl, hlast, Int.add_zero]
      rw [← Int.mul_add]
      congr 1
      rw [← ih, foldl_range_shift]
      simp [binom]
    have hcomb : u * u ^ p + ((-v) * (u - v) ^ p + u * (List.range (p + 1)).foldl
        (fun acc x => acc + (-1 : Int) ^ (x + 1) * (binom p (x + 1) : Int) * u ^ (p - (x + 1)) * v ^ (x + 1)) 0)
        = (u - v) ^ (p + 1) := by
      rw [Int.pow_succ (u - v) p, Int.mul_comm ((u - v) ^ p) (u - v), Int.sub_mul, ← hshift2]
      have hneg : (-v) * (u - v) ^ p = -(v * (u - v) ^ p) := Int.neg_mul v ((u - v) ^ p)
      rw [hneg]
      omega
    exact hcomb
