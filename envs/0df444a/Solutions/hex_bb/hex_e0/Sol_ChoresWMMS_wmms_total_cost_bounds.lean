-- Prove2me | solution 1 for ChoresWMMS.wmms_total_cost_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:50:33.543274+00:00
-- url     : https://prove2.me/submissions/4daf0182-a6f7-4c52-b022-8f2cc59b80bb

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hpos : ∀ j, 0 < I.w j) (i : N)
    (hnn : ∀ e, 0 ≤ I.v i e) :
    (∀ j, WMMS I i ≤ I.w i * I.cost i univ / I.w j) ∧
      I.w i * I.cost i univ / ∑ j, I.w j ≤ WMMS I i := by
  constructor
  · intro j
    unfold WMMS
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hpos i).le
    refine le_trans (Finset.inf'_le _ (mem_univ (fun _ => j))) ?_
    unfold unfairness
    apply Finset.sup'_le; intro k _
    by_cases hk : k = j
    · subst hk
      have : bundle (fun _ : M => k) k = univ := by ext e; simp [bundle]
      rw [this]
    · have : bundle (fun _ : M => j) k = ∅ := by
        ext e; simp [bundle, Ne.symm hk]
      rw [this]
      simp only [Instance.cost, Finset.sum_empty, zero_div]
      exact div_nonneg (Finset.sum_nonneg (fun e _ => hnn e)) (hpos j).le
  · have hS : 0 < ∑ j, I.w j := Finset.sum_pos (fun j _ => hpos j) univ_nonempty
    unfold WMMS
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hpos i).le
    apply Finset.le_inf'; intro A _
    set U := unfairness I i A
    have hle : ∀ j, I.cost i (bundle A j) ≤ U * I.w j := by
      intro j
      have h := Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j)
      rw [div_le_iff₀ (hpos j)] at h
      exact h
    have htot : I.cost i univ = ∑ j, I.cost i (bundle A j) := by
      unfold Instance.cost bundle
      rw [← Finset.sum_fiberwise univ A]
    rw [div_le_iff₀ hS, htot, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hle j)
