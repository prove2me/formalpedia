-- Prove2me | solution 1 for ChoresWMMS.item_cost_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:40:18.87237+00:00
-- url     : https://prove2.me/submissions/5af4a82d-1300-4821-8b40-c16ae652563e

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hpos : ∀ j, 0 < I.w j)
    (hnn : ∀ i e, 0 ≤ I.v i e) :
    (∀ (i : N) (W : ℝ), (∀ j, I.w j ≤ W) → ∀ e, I.w i * I.v i e / W ≤ WMMS I i) ∧
      ∀ (α : ℝ) (A : M → N), IsApproxWMMS I α A → ∀ e, I.v (A e) e ≤ α * WMMS I (A e) := by
  constructor
  · intro i W hW e
    obtain ⟨j0⟩ := (inferInstance : Nonempty N)
    have hW0 : 0 < W := lt_of_lt_of_le (hpos j0) (hW j0)
    unfold WMMS
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hpos i).le
    apply Finset.le_inf'
    intro A _
    have h1 : I.v i e ≤ I.cost i (bundle A (A e)) := by
      unfold Instance.cost
      exact Finset.single_le_sum (fun x _ => hnn i x) (by simp [bundle])
    have h2 : I.cost i (bundle A (A e)) / I.w (A e) ≤ unfairness I i A :=
      Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ _)
    calc I.v i e / W ≤ I.v i e / I.w (A e) :=
          div_le_div_of_nonneg_left (hnn i e) (hpos _) (hW _)
      _ ≤ I.cost i (bundle A (A e)) / I.w (A e) := div_le_div_of_nonneg_right h1 (hpos _).le
      _ ≤ unfairness I i A := h2
  · intro α A hA e
    refine le_trans ?_ (hA (A e))
    unfold Instance.cost
    exact Finset.single_le_sum (fun x _ => hnn (A e) x) (by simp [bundle])
