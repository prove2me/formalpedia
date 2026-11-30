-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_15_msf_charging
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:10.395301+00:00
-- url     : https://prove2.me/submissions/d3762841-68c4-49a1-b6ca-06c78867e11a

import Mathlib

theorem solution {V κ : Type} [Fintype κ] [DecidableEq κ] (E : Finset (V × V)) (w : V × V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (cell : V → κ) (I : Finset κ) (m : κ → ℝ)
    (hm : ∀ P ∈ I, m P ≤ ∑ e ∈ E, if cell e.1 = P ∨ cell e.2 = P then w e else 0) :
    ∑ P ∈ I, m P ≤ 2 * ∑ e ∈ E, w e := by
  have hcount : ∀ e : V × V,
      ∑ P : κ, (if cell e.1 = P ∨ cell e.2 = P then w e else 0) ≤ 2 * w e := by
    intro e
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : Finset.univ.filter (fun P => cell e.1 = P ∨ cell e.2 = P) ⊆ {cell e.1, cell e.2} := by
      intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      rcases hP with h | h <;> simp [h]
    have hc : ((Finset.univ.filter (fun P => cell e.1 = P ∨ cell e.2 = P)).card : ℝ) ≤ 2 := by
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      simp only [Finset.card_singleton] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hc (hw e)
  calc ∑ P ∈ I, m P ≤ ∑ P ∈ I, ∑ e ∈ E, (if cell e.1 = P ∨ cell e.2 = P then w e else 0) :=
        Finset.sum_le_sum hm
    _ ≤ ∑ P : κ, ∑ e ∈ E, (if cell e.1 = P ∨ cell e.2 = P then w e else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun P _ _ => Finset.sum_nonneg fun e _ => by split_ifs <;> simp [hw e])
    _ = ∑ e ∈ E, ∑ P : κ, (if cell e.1 = P ∨ cell e.2 = P then w e else 0) := Finset.sum_comm
    _ ≤ ∑ e ∈ E, 2 * w e := Finset.sum_le_sum fun e _ => hcount e
    _ = 2 * ∑ e ∈ E, w e := by rw [Finset.mul_sum]
