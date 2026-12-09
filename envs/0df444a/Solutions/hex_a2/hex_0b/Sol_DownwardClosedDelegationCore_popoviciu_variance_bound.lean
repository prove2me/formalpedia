-- Prove2me | solution 1 for DownwardClosedDelegationCore.popoviciu_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:01:32.330914+00:00
-- url     : https://prove2.me/submissions/1da800bd-dd8d-49ec-9733-bb47d93951e4

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q
import Theorems.hex_74.hex_e9.Thm_DownwardClosedDelegationCore_sumFin_le
import Theorems.hex_e3.hex_c6.Thm_DownwardClosedDelegationCore_sumFin_mul_left

open DownwardClosedDelegationCore

theorem solution {n : Nat} (M : Int) (v : Fin n → Int)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ M) :
    let S := sumFin v
    4 * ((n : Int) * sumFin (fun i => v i * v i) - S * S) ≤
      ((n : Int) * M) * ((n : Int) * M) := by
  dsimp only
  let S := sumFin v
  have hsq_le : sumFin (fun i => v i * v i) ≤ M * S := by
    have h1 : sumFin (fun i => v i * v i) ≤ sumFin (fun i => M * v i) := by
      apply sumFin_le
      intro i
      have hi := hv i
      have hd : 0 ≤ (M - v i) * v i := Int.mul_nonneg (by omega) hi.1
      rw [Int.sub_mul] at hd
      omega
    rw [sumFin_mul_left] at h1
    exact h1
  have h1 : (n : Int) * sumFin (fun i => v i * v i) ≤ (n : Int) * (M * S) := by
    have hn : (0 : Int) ≤ (n : Int) := by omega
    have hd : 0 ≤ (n : Int) * (M * S - sumFin (fun i => v i * v i)) := Int.mul_nonneg hn (by omega)
    rw [Int.mul_sub] at hd
    omega
  have hprod : 4 * ((n : Int) * (M * S) - S * S) ≤ ((n : Int) * M) * ((n : Int) * M) := by
    let A := (n : Int) * M
    have hsq : 0 ≤ (A - 2 * S) * (A - 2 * S) := by
      by_cases h : 0 ≤ A - 2 * S
      · exact Int.mul_nonneg h h
      · have h2 : 0 ≤ -(A - 2 * S) := by omega
        have h3 := Int.mul_nonneg h2 h2
        rw [Int.neg_mul_neg] at h3
        exact h3
    have hexp : (A - 2 * S) * (A - 2 * S) = A * A - 4 * (A * S - S * S) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (2 * S) A]
      have h2S : (2 * S) * (2 * S) = 4 * (S * S) := by
        calc (2 * S) * (2 * S) = 2 * (S * (2 * S)) := Int.mul_assoc _ _ _
          _ = 2 * (2 * (S * S)) := by rw [← Int.mul_assoc S 2 S, Int.mul_comm S 2, Int.mul_assoc]
          _ = 4 * (S * S) := by rw [← Int.mul_assoc]; rfl
      have hAS : A * (2 * S) = 2 * (A * S) := by
        calc A * (2 * S) = (A * 2) * S := (Int.mul_assoc _ _ _).symm
          _ = (2 * A) * S := by rw [Int.mul_comm A 2]
          _ = 2 * (A * S) := Int.mul_assoc _ _ _
      rw [h2S, hAS, Int.mul_sub]; omega
    have hASeq : (n : Int) * (M * S) = A * S := (Int.mul_assoc (n : Int) M S).symm
    have hAA : A * A = ((n : Int) * M) * ((n : Int) * M) := rfl
    rw [hASeq, ← hAA]
    omega
  have hS : sumFin v = S := rfl
  rw [hS]
  omega
