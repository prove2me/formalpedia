-- Prove2me | solution 1 for StrongBMVStabilitySharp.S2_mat2_diag_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:46:55.097717+00:00
-- url     : https://prove2.me/submissions/fcb83215-2505-4660-aa00-819e0b608d06

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_56.hex_87.Thm_StrongBMVStabilitySharp_mat2_pow_diag
import Theorems.hex_88.hex_19.Thm_StrongBMVStabilitySharp_sumInt_add
import Theorems.hex_1b.hex_91.Thm_StrongBMVStabilitySharp_sumInt_congr
import Theorems.hex_f2.hex_b6.Thm_StrongBMVStabilitySharp_sumInt_const
import Theorems.hex_75.hex_08.Thm_StrongBMVStabilitySharp_sumInt_mul_left
import Theorems.hex_df.hex_71.Thm_StrongBMVStabilitySharp_sumInt_mul_right
import Theorems.hex_78.hex_c8.Thm_StrongBMVStabilitySharp_sumInt_reverse
import Theorems.hex_04.hex_bd.Thm_StrongBMVStabilitySharp_sumMat2_a11
import Theorems.hex_ae.hex_0b.Thm_StrongBMVStabilitySharp_sumMat2_a12
import Theorems.hex_92.hex_45.Thm_StrongBMVStabilitySharp_sumMat2_a21
import Theorems.hex_d0.hex_1a.Thm_StrongBMVStabilitySharp_sumMat2_a22
import Theorems.hex_0f.hex_53.Thm_StrongBMVStabilitySharp_sum_diag_shift
import Theorems.hex_4a.hex_a6.Thm_StrongBMVStabilitySharp_sum_diag_shift_rev
import Theorems.hex_d7.hex_57.Thm_StrongBMVStabilitySharp_sum_diag_shift_sum

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m : Nat) (hm : m ≥ 2) (r b1 b12 b2 : Int) :
    S2_mat2 m (Mat2.diag 1 r) (Mat2.sym b1 b12 b2) =
      ⟨triM m * (b1 * b1) + (b12 * b12) * polyP m r,
       b12 * (b1 * polyP m r + b2 * polyQ m r),
       b12 * (b1 * polyP m r + b2 * polyQ m r),
       triM m * (b2 * b2) * (r ^ (m - 2)) + (b12 * b12) * polyQ m r⟩ := by
  have hnotlt : ¬ (m < 2) := by omega
  unfold S2_mat2 polyP polyQ triM
  simp only [hnotlt, ↓reduceIte]
  have hd1 : m - 1 = (m - 2) + 1 := by omega
  rw [hd1]
  generalize m - 2 = d
  have hword : ∀ i j : Nat,
      let k := d - i - j
      Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
        (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) k)
      = ⟨b1 * b1 + (b12 * b12) * (r ^ j),
         b12 * (b1 * (r ^ k) + b2 * (r ^ (j + k))),
         b12 * (b1 * (r ^ i) + b2 * (r ^ (i + j))),
         (b2 * b2) * (r ^ (i + j + k)) + (b12 * b12) * (r ^ (i + k))⟩ := by
    intro i j
    dsimp only
    rw [mat2_pow_diag, mat2_pow_diag, mat2_pow_diag]
    rw [Int.one_pow, Int.one_pow, Int.one_pow]
    simp only [Mat2.mul, Mat2.diag, Mat2.sym, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
      Int.add_zero, Int.zero_add]
    congr 1
    · rw [Int.mul_right_comm b12 (r ^ j) b12]
    · rw [Int.add_mul, Int.mul_add, Int.pow_add]
      have t0 : b1 * b12 * r ^ (d - i - j) = b12 * (b1 * r ^ (d - i - j)) := by
        rw [Int.mul_comm b1 b12, Int.mul_assoc]
      have t1 : b12 * (r ^ j) * b2 * (r ^ (d - i - j)) = b12 * (b2 * (r ^ j * r ^ (d - i - j))) := by
        calc b12 * (r ^ j) * b2 * (r ^ (d - i - j))
            = b12 * ((r ^ j) * (b2 * (r ^ (d - i - j)))) := by simp only [Int.mul_assoc]
        _ = b12 * (b2 * (r ^ j * r ^ (d - i - j))) := by rw [Int.mul_left_comm (r ^ j) b2]
      rw [t0, t1]
    · rw [Int.mul_add, Int.pow_add]
      have t1 : r ^ i * b12 * b1 = b12 * (b1 * r ^ i) := by
        rw [Int.mul_comm (r ^ i) b12, Int.mul_assoc, Int.mul_comm (r ^ i) b1]
      have t2 : r ^ i * b2 * r ^ j * b12 = b12 * (b2 * (r ^ i * r ^ j)) := by
        calc r ^ i * b2 * r ^ j * b12
            = b12 * (r ^ i * b2 * r ^ j) := Int.mul_comm _ b12
        _ = b12 * (r ^ i * (b2 * r ^ j)) := by rw [Int.mul_assoc]
        _ = b12 * (b2 * (r ^ i * r ^ j)) := by rw [Int.mul_left_comm (r ^ i) b2]
      rw [t1, t2]
    · rw [Int.add_mul, Int.pow_add, Int.pow_add, Int.pow_add]
      have t1 : r ^ i * b12 * b12 * r ^ (d - i - j) = b12 * b12 * (r ^ i * r ^ (d - i - j)) := by
        calc r ^ i * b12 * b12 * r ^ (d - i - j)
            = r ^ i * (b12 * b12 * r ^ (d - i - j)) := by simp only [Int.mul_assoc]
        _ = b12 * b12 * (r ^ i * r ^ (d - i - j)) := Int.mul_left_comm (r ^ i) (b12 * b12) _
      have t2 : r ^ i * b2 * r ^ j * b2 * r ^ (d - i - j) = b2 * b2 * (r ^ i * r ^ j * r ^ (d - i - j)) := by
        calc r ^ i * b2 * r ^ j * b2 * r ^ (d - i - j)
            = (r ^ i * b2) * (r ^ j * (b2 * r ^ (d - i - j))) := by simp only [Int.mul_assoc]
        _ = (r ^ i * b2) * (b2 * (r ^ j * r ^ (d - i - j))) := by rw [Int.mul_left_comm (r ^ j) b2]
        _ = r ^ i * (b2 * (b2 * (r ^ j * r ^ (d - i - j)))) := by rw [Int.mul_assoc]
        _ = r ^ i * ((b2 * b2) * (r ^ j * r ^ (d - i - j))) := by rw [← Int.mul_assoc b2 b2]
        _ = (b2 * b2) * (r ^ i * (r ^ j * r ^ (d - i - j))) := Int.mul_left_comm (r ^ i) (b2 * b2) _
        _ = (b2 * b2) * (r ^ i * r ^ j * r ^ (d - i - j)) := by rw [Int.mul_assoc (r ^ i)]
      rw [t1, t2]; omega
  -- Extract all 4 entries cleanly via sumMat2 projection lemmas
  cases h : sumMat2 (d + 1) (fun i =>
      sumMat2 (d - i + 1) (fun j =>
        Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
          (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j)))) with
  | mk x11 x12 x21 x22 =>
    have e11 : x11 = sumInt (d + 1) (fun i => ((d + 1 - i : Nat) : Int)) * (b1 * b1) +
        b12 * b12 * sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * r ^ j) := by
      have s := sumMat2_a11 (d + 1) (fun i =>
        sumMat2 (d - i + 1) (fun j =>
          Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
            (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j))))
      rw [h] at s; dsimp at s; rw [s]
      have h1 : sumInt (d + 1) (fun i => (sumMat2 (d - i + 1) (fun j =>
          Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
            (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j)))).a11)
        = sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => b1 * b1)
            + sumInt (d - i + 1) (fun j => b12 * b12 * r ^ j)) := by
        apply sumInt_congr; intro i _
        rw [sumMat2_a11, ← sumInt_add]
        apply sumInt_congr; intro j _; rw [hword i j]
      rw [h1, sumInt_add]
      have p1 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => b1 * b1))
              = sumInt (d + 1) (fun i => ((d + 1 - i : Nat) : Int)) * (b1 * b1) := by
        rw [← sumInt_mul_right]
        apply sumInt_congr; intro i hi
        rw [sumInt_const]
        have heq : d - i + 1 = d + 1 - i := by omega
        rw [heq]
      have p2 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b12 * b12 * r ^ j))
              = b12 * b12 * sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * r ^ j) := by
        have hstep : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b12 * b12 * r ^ j))
                   = b12 * b12 * sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => r ^ j)) := by
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro i _
          exact sumInt_mul_left (d - i + 1) (b12 * b12) (fun j => r ^ j)
        rw [hstep, sum_diag_shift]
      rw [p1, p2]
    have e12 : x12 = b12 * (b1 * sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * r ^ j)
        + b2 * sumInt (d + 1) (fun j => ((j + 1 : Nat) : Int) * r ^ j)) := by
      have s := sumMat2_a12 (d + 1) (fun i =>
        sumMat2 (d - i + 1) (fun j =>
          Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
            (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j))))
      rw [h] at s; dsimp at s; rw [s]
      have h1 : sumInt (d + 1) (fun i => (sumMat2 (d - i + 1) (fun j =>
          Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
            (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j)))).a12)
        = b12 * (sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b1 * r ^ (d - i - j)))
            + sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b2 * r ^ (d - i)))) := by
        rw [← sumInt_add, ← sumInt_mul_left]
        apply sumInt_congr; intro i hi
        rw [sumMat2_a12, ← sumInt_add, ← sumInt_mul_left]
        apply sumInt_congr; intro j hj
        rw [hword i j]; dsimp
        have hjk : j + (d - i - j) = d - i := by omega
        rw [hjk]
      rw [h1]
      have p1 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b1 * r ^ (d - i - j)))
              = b1 * sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * r ^ j) := by
        have hs : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b1 * r ^ (d - i - j)))
                = b1 * sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => r ^ (d - i - j))) := by
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro i _
          exact sumInt_mul_left (d - i + 1) b1 (fun j => r ^ (d - i - j))
        rw [hs, sum_diag_shift_rev]
      have p2 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => b2 * r ^ (d - i)))
              = b2 * sumInt (d + 1) (fun j => ((j + 1 : Nat) : Int) * r ^ j) := by
        have hs : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => b2 * r ^ (d - i)))
                = b2 * sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => r ^ (d - i))) := by
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro i _
          exact sumInt_mul_left (d - i + 1) b2 (fun _ => r ^ (d - i))
        rw [hs, sum_diag_shift_sum]
      rw [p1, p2]
    have e21 : x21 = b12 * (b1 * sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * r ^ j)
        + b2 * sumInt (d + 1) (fun j => ((j + 1 : Nat) : Int) * r ^ j)) := by
      have s := sumMat2_a21 (d + 1) (fun i =>
        sumMat2 (d - i + 1) (fun j =>
          Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
            (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j))))
      rw [h] at s; dsimp at s; rw [s]
      have h1 : sumInt (d + 1) (fun i => (sumMat2 (d - i + 1) (fun j =>
          Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
            (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j)))).a21)
        = b12 * (sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => b1 * r ^ i))
            + sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b2 * r ^ (i + j)))) := by
        rw [← sumInt_add, ← sumInt_mul_left]
        apply sumInt_congr; intro i _
        rw [sumMat2_a21, ← sumInt_add, ← sumInt_mul_left]
        apply sumInt_congr; intro j _; rw [hword i j]
      rw [h1]
      have p1 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => b1 * r ^ i))
              = b1 * sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * r ^ j) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro i hi
        rw [sumInt_const]
        have heq : d - i + 1 = d + 1 - i := by omega
        rw [heq, Int.mul_left_comm]
      have p2 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b2 * r ^ (i + j)))
              = b2 * sumInt (d + 1) (fun j => ((j + 1 : Nat) : Int) * r ^ j) := by
        have hs : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b2 * r ^ (i + j)))
                = b2 * sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => r ^ (i + j))) := by
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro i _
          exact sumInt_mul_left (d - i + 1) b2 (fun j => r ^ (i + j))
        rw [hs]
        congr 1
        have hrev1 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => r ^ (i + j)))
                   = sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => r ^ (d - j))) := by
          apply sumInt_congr; intro i hi
          rw [← sumInt_reverse (d - i + 1) (fun j => r ^ (i + j))]
          apply sumInt_congr; intro j hj
          have heq : i + (d - i + 1 - 1 - j) = d - j := by omega
          rw [heq]
        rw [hrev1, sum_diag_shift, ← sumInt_reverse (d + 1) (fun j => ((j + 1 : Nat) : Int) * r ^ j)]
        apply sumInt_congr; intro j hj
        have h1' : d + 1 - 1 - j = d - j := by omega
        have h2' : d - j + 1 = d + 1 - j := by omega
        rw [h1', h2']
      rw [p1, p2]
    have e22 : x22 = sumInt (d + 1) (fun i => ((d + 1 - i : Nat) : Int)) * (b2 * b2) * r ^ d +
        b12 * b12 * sumInt (d + 1) (fun j => ((j + 1 : Nat) : Int) * r ^ j) := by
      have s := sumMat2_a22 (d + 1) (fun i =>
        sumMat2 (d - i + 1) (fun j =>
          Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
            (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j))))
      rw [h] at s; dsimp at s; rw [s]
      have h1 : sumInt (d + 1) (fun i => (sumMat2 (d - i + 1) (fun j =>
          Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow (Mat2.diag 1 r) i) (Mat2.sym b1 b12 b2))
            (Mat2.pow (Mat2.diag 1 r) j)) (Mat2.sym b1 b12 b2)) (Mat2.pow (Mat2.diag 1 r) (d - i - j)))).a22)
        = sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => b2 * b2 * r ^ d)
            + sumInt (d - i + 1) (fun j => b12 * b12 * r ^ (d - j))) := by
        apply sumInt_congr; intro i hi
        rw [sumMat2_a22, ← sumInt_add]
        apply sumInt_congr; intro j hj
        rw [hword i j]; dsimp
        have hijk : i + j + (d - i - j) = d := by omega
        have hik : i + (d - i - j) = d - j := by omega
        rw [hijk, hik]
      rw [h1, sumInt_add]
      have p1 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => b2 * b2 * r ^ d))
              = sumInt (d + 1) (fun i => ((d + 1 - i : Nat) : Int)) * (b2 * b2) * r ^ d := by
        rw [Int.mul_assoc (sumInt (d + 1) (fun i => ((d + 1 - i : Nat) : Int))) (b2 * b2) (r ^ d), ← sumInt_mul_right]
        apply sumInt_congr; intro i hi
        rw [sumInt_const]
        have heq : d - i + 1 = d + 1 - i := by omega
        rw [heq]
      have p2 : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b12 * b12 * r ^ (d - j)))
              = b12 * b12 * sumInt (d + 1) (fun j => ((j + 1 : Nat) : Int) * r ^ j) := by
        have hs : sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => b12 * b12 * r ^ (d - j)))
                = b12 * b12 * sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => r ^ (d - j))) := by
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro i _
          exact sumInt_mul_left (d - i + 1) (b12 * b12) (fun j => r ^ (d - j))
        rw [hs, sum_diag_shift, ← sumInt_reverse (d + 1) (fun j => ((j + 1 : Nat) : Int) * r ^ j)]
        congr 1
        apply sumInt_congr; intro j hj
        have h1' : d + 1 - 1 - j = d - j := by omega
        have h2' : d - j + 1 = d + 1 - j := by omega
        rw [h1', h2']
      rw [p1, p2]
    rw [e11, e12, e21, e22]
