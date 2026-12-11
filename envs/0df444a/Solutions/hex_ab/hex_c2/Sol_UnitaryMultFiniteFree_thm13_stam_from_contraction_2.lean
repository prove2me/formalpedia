-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm13_stam_from_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:16:54.266912+00:00
-- url     : https://prove2.me/submissions/de1c5dbe-eccd-4068-bb88-8dab6389b798

import Theorems.hex_06.hex_1b.Thm_UnitaryMultFiniteFree_int_mul_nonneg
import Theorems.hex_62.hex_f6.Thm_UnitaryMultFiniteFree_int_mul_pos
import Theorems.hex_41.hex_3e.Thm_UnitaryMultFiniteFree_mul_four_rearrange
import Theorems.hex_1c.hex_16.Thm_UnitaryMultFiniteFree_thm12_stam_optimal_weight_identity

open UnitaryMultFiniteFree

theorem solution (PhiR PhiP PhiQ N : Int)
    (hR : 0 < PhiR) (hP : 0 < PhiP) (hQ : 0 < PhiQ)
    (hContr : N ≤ PhiR)
    (hCS : PhiR * PhiR * ((PhiP + PhiQ) * (PhiP + PhiQ)) ≤ N * (PhiQ * PhiQ * PhiP + PhiP * PhiP * PhiQ)) :
    PhiR * (PhiP + PhiQ) ≤ PhiP * PhiQ := by
  have hPQ_pos : 0 < PhiP + PhiQ := by omega
  have hOpt : PhiQ * PhiQ * PhiP + PhiP * PhiP * PhiQ = PhiP * PhiQ * (PhiP + PhiQ) :=
    thm12_stam_optimal_weight_identity PhiP PhiQ
  rw [hOpt] at hCS
  have hW_nonneg : 0 ≤ PhiP * PhiQ * (PhiP + PhiQ) :=
    int_mul_nonneg (int_mul_nonneg (by omega) (by omega)) (by omega)
  have hN_le : N * (PhiP * PhiQ * (PhiP + PhiQ)) ≤ PhiR * (PhiP * PhiQ * (PhiP + PhiQ)) :=
    Int.mul_le_mul_of_nonneg_right hContr hW_nonneg
  have hComb : PhiR * PhiR * ((PhiP + PhiQ) * (PhiP + PhiQ)) ≤ PhiR * (PhiP * PhiQ * (PhiP + PhiQ)) :=
    Int.le_trans hCS hN_le
  have hLHS : PhiR * PhiR * ((PhiP + PhiQ) * (PhiP + PhiQ))
      = (PhiR * (PhiP + PhiQ)) * (PhiR * (PhiP + PhiQ)) := by
    exact mul_four_rearrange PhiR PhiR (PhiP + PhiQ) (PhiP + PhiQ)
  have hRHS : PhiR * (PhiP * PhiQ * (PhiP + PhiQ))
      = (PhiR * (PhiP + PhiQ)) * (PhiP * PhiQ) := by
    rw [Int.mul_comm (PhiP * PhiQ) (PhiP + PhiQ), ← Int.mul_assoc]
  rw [hLHS, hRHS] at hComb
  have hFacPos : 0 < PhiR * (PhiP + PhiQ) := int_mul_pos hR hPQ_pos
  have hDiff : 0 ≤ (PhiR * (PhiP + PhiQ)) * (PhiP * PhiQ - PhiR * (PhiP + PhiQ)) := by
    rw [Int.mul_sub]
    omega
  cases h : (PhiP * PhiQ - PhiR * (PhiP + PhiQ)) with
  | ofNat k =>
    have hnn : 0 ≤ Int.ofNat k := Int.natCast_nonneg k
    omega
  | negSucc k =>
    have hNeg : (PhiR * (PhiP + PhiQ)) * Int.negSucc k < 0 := by
      have h1 : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
      rw [h1, Int.mul_neg]
      have h2 : 0 < (PhiR * (PhiP + PhiQ)) * Int.ofNat (k + 1) :=
        int_mul_pos hFacPos (by omega)
      omega
    rw [h] at hDiff
    omega
