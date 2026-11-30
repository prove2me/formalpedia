-- Prove2me | solution 1 for MetricTSPSublinear.line_metric_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:14.488624+00:00
-- url     : https://prove2.me/submissions/c2d09320-b35f-4257-b387-f7292e76093c

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Theorems.hex_05.hex_27.Thm_MetricTSPSublinear_tour_ge_mst_add_edge
import Theorems.hex_ef.hex_e1.Thm_MetricTSPSublinear_tsp_diam_bounds
import Theorems.hex_62.hex_d3.Thm_MetricTSPSublinear_mst_diam_bounds
import Theorems.hex_6a.hex_ae.Thm_MetricTSPSublinear_cutLP_pair_diam
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3

namespace LineMetricAux

theorem telescope : ∀ (k : ℕ) (y : Fin (k + 1) → ℝ),
    ∑ i : Fin k, (y i.succ - y i.castSucc) = y (Fin.last k) - y 0
  | 0, y => by simp
  | k + 1, y => by
    rw [Fin.sum_univ_castSucc]
    have ih := telescope k (fun j => y j.castSucc)
    simp only [Fin.succ_castSucc] at ih ⊢
    rw [ih, Fin.succ_last, Fin.castSucc_zero]
    ring

end LineMetricAux

open MetricTSPSublinear LineMetricAux in
theorem solution {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (a b : Fin n)
    (ha : ∀ i, x a ≤ x i) (hb : ∀ i, x i ≤ x b) :
    DoublingMST.IsMetric (fun i j => |x i - x j|) ∧
    DoublingMST.mstWeight (fun i j => |x i - x j|) = x b - x a ∧
    cutLP (fun i j => |x i - x j|) Finset.univ = x b - x a ∧
    MetricTSP.tspOpt (fun i j => |x i - x j|) = 2 * (x b - x a) := by
  set d : Fin n → Fin n → ℝ := fun i j => |x i - x j| with hd_def
  have hd : DoublingMST.IsMetric d := by
    refine ⟨fun i j => ?_, fun i j => abs_sub_comm _ _, fun i j k => abs_sub_le _ _ _⟩
    simp only [hd_def, abs_eq_zero, sub_eq_zero]
    exact ⟨fun h => hx h, fun h => h ▸ rfl⟩
  have hab : 0 ≤ x b - x a := by linarith [ha b]
  have hdab : d a b = x b - x a := by
    simp only [hd_def]; rw [abs_sub_comm, abs_of_nonneg hab]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := a.isLt; omega⟩
  -- sorted tour
  set σ := Tuple.sort x with hσ
  set y : Fin (k + 1) → ℝ := x ∘ σ with hy
  have hmono : Monotone y := Tuple.monotone_sort x
  have hylast : y (Fin.last k) = x b := by
    apply le_antisymm (hb _)
    have : x b = y (σ.symm b) := by simp [hy]
    rw [this]; exact hmono (Fin.le_last _)
  have hy0 : y 0 = x a := by
    apply le_antisymm _ (ha _)
    have : x a = y (σ.symm a) := by simp [hy]
    rw [this]; exact hmono (Fin.zero_le _)
  have hrot : ∀ i : Fin k, finRotate (k + 1) i.castSucc = i.succ := by
    intro i
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
    simp
  have hcost : MetricTSP.tourCost d σ = 2 * (x b - x a) := by
    unfold MetricTSP.tourCost
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin k, d (σ i.castSucc) (σ (finRotate (k + 1) i.castSucc)) =
        ∑ i : Fin k, (y i.succ - y i.castSucc) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hrot i]
      show |y i.castSucc - y i.succ| = _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i)))]
    rw [h1, telescope k y, finRotate_last]
    simp only [hd_def]
    have e1 : x (σ (Fin.last k)) = x b := hylast
    have e2 : x (σ 0) = x a := hy0
    rw [e1, e2, hylast, hy0, abs_of_nonneg hab]
    ring
  have hbdd : BddBelow {t : ℝ | ∃ π : Equiv.Perm (Fin (k + 1)), t = MetricTSP.tourCost d π} := by
    have : {t : ℝ | ∃ π : Equiv.Perm (Fin (k + 1)), t = MetricTSP.tourCost d π} =
        Set.range (fun π => MetricTSP.tourCost d π) := by
      ext t; simp [eq_comm]
    rw [this]; exact (Set.finite_range _).bddBelow
  have hTle : MetricTSP.tspOpt d ≤ 2 * (x b - x a) := hcost ▸ csInf_le hbdd ⟨σ, rfl⟩
  have hTge := (tsp_diam_bounds d hd).1 a b
  have hT : MetricTSP.tspOpt d = 2 * (x b - x a) := by rw [hdab] at hTge; linarith
  have hn1 : 1 ≤ k + 1 := by omega
  have hMge := (mst_diam_bounds hn1 d hd).1 a b
  have hMle := tour_ge_mst_add_edge hn1 d hd σ (Fin.last k)
  rw [hcost, finRotate_last] at hMle
  have hlast0 : d (σ (Fin.last k)) (σ 0) = x b - x a := by
    simp only [hd_def]
    have e1 : x (σ (Fin.last k)) = x b := hylast
    have e2 : x (σ 0) = x a := hy0
    rw [e1, e2, abs_of_nonneg hab]
  rw [hlast0] at hMle
  have hKge := (cutLP_pair_diam d hd).2 Finset.univ a (Finset.mem_univ _) b (Finset.mem_univ _)
  have hKle := (claim_3_3 d hd).1
  have h3 := le_max_right (DoublingMST.mstWeight d) (2 * cutLP d Finset.univ)
  refine ⟨hd, by rw [hdab] at hMge; linarith, by rw [hdab] at hKge; linarith, hT⟩
