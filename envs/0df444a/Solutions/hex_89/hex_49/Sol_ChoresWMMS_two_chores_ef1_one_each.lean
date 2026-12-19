-- Prove2me | solution 1 for ChoresWMMS.two_chores_ef1_one_each
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:19:40.756311+00:00
-- url     : https://prove2.me/submissions/c2c4975d-810c-4c28-afff-7b6f98d36be4

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution (I : ChoresWMMS.Instance (Fin 2) (Fin 2)) (hw : ∀ i, 0 < I.w i)
    (hv : ∀ i e, 0 < I.v i e) (A : Fin 2 → Fin 2) :
    (∀ i j, i ≠ j → (bundle A i).Nonempty →
      ∃ e ∈ bundle A i, I.cost i (bundle A i \ {e}) / I.w i ≤ I.cost i (bundle A j) / I.w j) ↔
    A 0 ≠ A 1 := by
  have hnn : ∀ i S, 0 ≤ I.cost i S := fun i S => Finset.sum_nonneg fun e _ => (hv i e).le
  have h0 : ∀ i, I.cost i (∅ : Finset (Fin 2)) = 0 := by intro i; simp [Instance.cost]
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  -- both items with agent k, none with j: weighted EF1 fails for k
  have bad : ∀ k j : Fin 2, k ≠ j → bundle A k = univ → bundle A j = ∅ →
      ¬ (∃ e ∈ bundle A k, I.cost k (bundle A k \ {e}) / I.w k ≤ I.cost k (bundle A j) / I.w j) := by
    intro k j _ hbk hbj ⟨e, _, he⟩
    rw [hbk, hbj, h0, zero_div] at he
    have hpos : 0 < I.cost k (univ \ {e}) := by
      unfold Instance.cost
      apply Finset.sum_pos (fun x _ => hv k x)
      rcases hfin e with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    have := div_pos hpos (hw k)
    linarith
  -- an agent with a single item satisfies weighted EF1
  have good : ∀ i j e, bundle A i = {e} →
      ∃ e ∈ bundle A i, I.cost i (bundle A i \ {e}) / I.w i ≤ I.cost i (bundle A j) / I.w j := by
    intro i j e he
    refine ⟨e, by rw [he]; exact mem_singleton_self e, ?_⟩
    rw [he, Finset.sdiff_self, h0, zero_div]
    exact div_nonneg (hnn _ _) (hw j).le
  rcases hfin (A 0) with ha | ha <;> rcases hfin (A 1) with hb | hb
  · -- both to agent 0
    have hb0 : bundle A 0 = univ := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    have hb1 : bundle A 1 = ∅ := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    simp only [ha, hb, ne_eq, not_true_eq_false, iff_false, not_forall]
    exact ⟨0, 1, by decide, by rw [hb0]; exact univ_nonempty, bad 0 1 (by decide) hb0 hb1⟩
  · -- e₀ to agent 0, e₁ to agent 1
    have hb0 : bundle A 0 = {0} := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    have hb1 : bundle A 1 = {1} := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    simp only [ha, hb, ne_eq, zero_ne_one, not_false_eq_true, iff_true]
    intro i j _ _
    rcases hfin i with rfl | rfl
    · exact good 0 j 0 hb0
    · exact good 1 j 1 hb1
  · -- e₀ to agent 1, e₁ to agent 0
    have hb0 : bundle A 0 = {1} := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    have hb1 : bundle A 1 = {0} := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    simp only [ha, hb, ne_eq, one_ne_zero, not_false_eq_true, iff_true]
    intro i j _ _
    rcases hfin i with rfl | rfl
    · exact good 0 j 1 hb0
    · exact good 1 j 0 hb1
  · -- both to agent 1
    have hb0 : bundle A 0 = ∅ := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    have hb1 : bundle A 1 = univ := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    simp only [ha, hb, ne_eq, not_true_eq_false, iff_false, not_forall]
    exact ⟨1, 0, by decide, by rw [hb1]; exact univ_nonempty, bad 1 0 (by decide) hb1 hb0⟩
