-- Prove2me | solution 1 for LinearSwapRegretCore.path_length_and_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:54:23.741591+00:00
-- url     : https://prove2.me/submissions/66205cdb-5fda-4464-bc5f-f7b18e7d63fd

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD
import Theorems.hex_ad.hex_fe.Thm_LinearSwapRegretCore_sq_nonneg
import Theorems.hex_c3.hex_89.Thm_LinearSwapRegretCore_sumFin_add
import Theorems.hex_47.hex_91.Thm_LinearSwapRegretCore_sumFin_mul_left
import Theorems.hex_e6.hex_1f.Thm_LinearSwapRegretCore_sumFin_nonneg

open LinearSwapRegretCore

theorem solution {n : Nat} (a b : Int) (x : Fin n → Int) :
    ((a + b) * (a + b) ≤ 2 * (a * a + b * b)) ∧
    (sumFin x * sumFin x ≤ (n : Int) * sumFin (fun i => x i * x i)) := by
  constructor
  · have hnn := sq_nonneg (a - b)
    have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    rw [h1]; rw [h2] at hnn; omega
  · let S := sumFin x
    have hconst : ∀ (m : Nat) (c : Int), sumFin (fun _ : Fin m => c) = (m : Int) * c := by
      intro m c
      induction m with
      | zero => unfold sumFin; simp
      | succ m ih =>
        unfold sumFin; dsimp only; rw [ih]
        have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [hc, Int.add_mul, Int.one_mul]
    have hnn : 0 ≤ sumFin (fun i => ((n : Int) * x i - S) * ((n : Int) * x i - S)) :=
      sumFin_nonneg _ (fun i => sq_nonneg _)
    have hexp : (fun i : Fin n => ((n : Int) * x i - S) * ((n : Int) * x i - S)) =
        (fun i : Fin n => ((n : Int) * (n : Int)) * (x i * x i) + (-2 * (n : Int) * S) * x i + S * S) := by
      funext i
      have h1 : ((n : Int) * x i - S) * ((n : Int) * x i - S) =
          ((n : Int) * x i) * ((n : Int) * x i) - 2 * (((n : Int) * x i) * S) + S * S := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S ((n : Int) * x i)]; omega
      have h2 : ((n : Int) * x i) * ((n : Int) * x i) = ((n : Int) * (n : Int)) * (x i * x i) := by
        calc ((n : Int) * x i) * ((n : Int) * x i)
            = (n : Int) * (x i * ((n : Int) * x i)) := Int.mul_assoc _ _ _
          _ = (n : Int) * ((n : Int) * (x i * x i)) := by rw [← Int.mul_assoc (x i) (n : Int) (x i), Int.mul_comm (x i) (n : Int), Int.mul_assoc]
          _ = ((n : Int) * (n : Int)) * (x i * x i) := (Int.mul_assoc _ _ _).symm
      have h3 : (-2 * (n : Int) * S) * x i = -(2 * (((n : Int) * x i) * S)) := by
        have ha : (-2 * (n : Int) * S) * x i = (-2) * (((n : Int) * x i) * S) := by
          calc (-2 * (n : Int) * S) * x i
              = (-2) * ((n : Int) * S * x i) := by rw [Int.mul_assoc (-2), Int.mul_assoc (-2)]
            _ = (-2) * ((n : Int) * (x i * S)) := by rw [Int.mul_assoc (n : Int) S (x i), Int.mul_comm S (x i)]
            _ = (-2) * (((n : Int) * x i) * S) := by rw [← Int.mul_assoc (n : Int) (x i) S]
        rw [ha]; omega
      rw [h1, h2, h3]; omega
    rw [hexp, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, hconst n (S * S)] at hnn
    have hS : sumFin x = S := rfl
    rw [hS] at hnn
    have hr1 : (-2 * (n : Int) * S) * S = -(2 * ((n : Int) * (S * S))) := by
      have : (-2 * (n : Int) * S) * S = (-2) * ((n : Int) * (S * S)) := by
        rw [Int.mul_assoc (-2), Int.mul_assoc (-2), Int.mul_assoc (n : Int) S S]
      rw [this]; omega
    rw [hr1] at hnn
    cases n with
    | zero =>
      unfold sumFin at hS ⊢
      simp
    | succ m =>
      have hpos : (0 : Int) < ((m + 1 : Nat) : Int) := by omega
      have hfac : ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) * sumFin (fun i => x i * x i) - S * S) =
          (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)) * sumFin (fun i => x i * x i) -
          ((m + 1 : Nat) : Int) * (S * S) := by
        rw [Int.mul_sub, ← Int.mul_assoc]
      have hprod_nn : 0 ≤ ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) * sumFin (fun i => x i * x i) - S * S) := by
        rw [hfac]; omega
      by_cases hlt : ((m + 1 : Nat) : Int) * sumFin (fun i => x i * x i) - S * S < 0
      · have hneg : ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) * sumFin (fun i => x i * x i) - S * S) < 0 :=
          Int.mul_neg_of_pos_of_neg hpos hlt
        omega
      · rw [hS]; omega
