-- Prove2me | solution 1 for ChoresWMMS.table_1_proportional
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:37:08.326988+00:00
-- url     : https://prove2.me/submissions/a300adca-e69c-47a6-b06f-f295131665fa

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    (∀ A : Fin 2 → Fin 2,
      (∀ i, (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).cost i
          (bundle A i) ≤
        (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).w i *
        (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).cost i univ) ↔
        A 0 = 0 ∧ A 1 = 1) ∧
    (∀ i, (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).cost i
          (bundle (fun e => e) i) =
        (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).w i *
        (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).cost i univ) ∧
    (∀ A : Fin 2 → Fin 2, ∃ i,
      (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).w i *
        (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).cost i univ <
      (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : ChoresWMMS.Instance (Fin 2) (Fin 2)).cost i
          (bundle A i)) := by
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hb : ∀ (A : Fin 2 → Fin 2) (f : Fin 2 → ℝ) (i : Fin 2),
      ∑ e ∈ bundle A i, f e = (if A 0 = i then f 0 else 0) + (if A 1 = i then f 1 else 0) := by
    intro A f i
    unfold bundle
    rw [Finset.sum_filter, Fin.sum_univ_two]
  refine ⟨fun A => ?_, fun i => ?_, fun A => ?_⟩
  · simp only [Instance.cost, hb, Fin.sum_univ_two]
    rcases hfin (A 0) with ha | ha <;> rcases hfin (A 1) with hb' | hb' <;>
      simp [ha, hb', Fin.forall_fin_two] <;> intros <;> linarith
  · simp only [Instance.cost, hb, Fin.sum_univ_two]
    rcases hfin i with rfl | rfl <;> simp
  · simp only [Instance.cost, hb, Fin.sum_univ_two]
    rcases hfin (A 0) with ha | ha <;> rcases hfin (A 1) with hb' | hb'
    · exact ⟨0, by simp [ha, hb']; linarith⟩
    · exact ⟨1, by simp [ha, hb']; linarith⟩
    · exact ⟨1, by simp [ha, hb']; linarith⟩
    · exact ⟨1, by simp [ha, hb']; linarith⟩
