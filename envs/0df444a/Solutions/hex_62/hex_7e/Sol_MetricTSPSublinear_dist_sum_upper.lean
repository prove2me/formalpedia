-- Prove2me | solution 1 for MetricTSPSublinear.dist_sum_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:33.008778+00:00
-- url     : https://prove2.me/submissions/9d1837f7-a2f9-4639-ac0c-7f0e146d7d70

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_62.hex_d3.Thm_MetricTSPSublinear_mst_diam_bounds
import Theorems.hex_ef.hex_e1.Thm_MetricTSPSublinear_tsp_diam_bounds

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    ∑ u, ∑ v, d u v ≤ (n : ℝ) * ((n : ℝ) - 1) * DoublingMST.mstWeight d ∧
    2 * ∑ u, ∑ v, d u v ≤ (n : ℝ) * ((n : ℝ) - 1) * MetricTSP.tspOpt d := by
  classical
  -- row bound: for a fixed u, the row sum has n-1 nonzero terms, each bounded by B
  have row : ∀ (u : Fin n) (B : ℝ), (∀ v, d u v ≤ B) →
      ∑ v, d u v ≤ ((n : ℝ) - 1) * B := by
    intro u B hB
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), (hd.1 u u).2 rfl, add_zero]
    have h := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ.erase u) => hB v)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)
    rw [Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have hM : ∀ u : Fin n, ∑ v, d u v ≤ ((n : ℝ) - 1) * DoublingMST.mstWeight d := by
    intro u
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)
    exact row u _ ((mst_diam_bounds hn d hd).1 u)
  have hT : ∀ u : Fin n, 2 * ∑ v, d u v ≤ ((n : ℝ) - 1) * MetricTSP.tspOpt d := by
    intro u
    have h := row u (MetricTSP.tspOpt d / 2) (fun v => by
      have := (tsp_diam_bounds d hd).1 u v; linarith)
    linarith
  constructor
  · have h := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin n))) => hM u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  · have h := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin n))) => hT u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at h
    linarith
