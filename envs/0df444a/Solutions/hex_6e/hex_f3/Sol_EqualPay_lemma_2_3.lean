-- Prove2me | solution 1 for EqualPay.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:21:40.626295+00:00
-- url     : https://prove2.me/submissions/384d161e-d1cd-49e3-b45d-e6d5ef88a622

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false

open EqualPay Finset

private lemma diminishing {m : ℕ} {f : Finset (Fin m) → ℝ} (hm : Monotone f) (hs : IsSubmodular f)
    {X Y : Finset (Fin m)} (h : X ⊆ Y) (D : Finset (Fin m)) :
    f (Y ∪ D) - f Y ≤ f (X ∪ D) - f X := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [union_insert, union_insert]
    by_cases hy : a ∈ Y ∪ D
    · rw [insert_eq_of_mem hy]
      exact ih.trans (sub_le_sub (hm (subset_insert a (X ∪ D))) le_rfl)
    · linarith [hs _ _ a (union_subset_union h (Subset.refl D)) hy]

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (hsub : IsSubmodular I.f)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) (S : Finset (Fin m)) (hS : I.IsSubsetStable α S)
    (hzero : ∀ i, α i = 0 → I.part S i = ∅) (Sd : Finset (Fin m)) (hSd : I.IsNE (fun i => 2 * α i) Sd) :
    I.f S / 2 ≤ I.f Sd := by
  have localGain (i : Fin n) :
      2 * (I.f (Sd ∪ I.part S i) - I.f Sd) ≤ I.f S - I.f (I.rest S i) := by
    have hr : I.rest S i ⊆ S := filter_subset _ _
    by_cases hz : α i = 0
    · rw [hzero i hz, union_empty, sub_self, mul_zero]
      exact sub_nonneg.mpr (hI.1.2.1 hr)
    have hp := (hα i).lt_of_ne (Ne.symm hz)
    have hD : I.part Sd i ∪ I.part S i ⊆ I.actions i := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hj with h | h <;> exact (mem_filter.mp h).2
    have hn := hSd i _ hD
    have hu : I.rest Sd i ∪ (I.part Sd i ∪ I.part S i) = Sd ∪ I.part S i := by
      ext j
      simp [Instance.rest, Instance.part]
      tauto
    rw [hu] at hn
    have hc : I.cost (I.part Sd i ∪ I.part S i) ≤ I.cost (I.part Sd i) + I.cost (I.part S i) := by
      unfold Instance.cost
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => hI.1.1 j)
    have hd := hS i ∅ (empty_subset _)
    rw [union_empty, show I.cost ∅ = 0 by simp [Instance.cost]] at hd
    apply le_of_mul_le_mul_left _ hp
    linarith
  have combined (G : Finset (Fin n)) :
      2 * (I.f (Sd ∪ I.restrictAgents S G) - I.f Sd) ≤ I.f (I.restrictAgents S G) := by
    induction G using Finset.induction_on with
    | empty => simp [Instance.restrictAgents, hI.1.2.2]
    | @insert i G hi ih =>
      have hstep : I.restrictAgents S (insert i G) = I.restrictAgents S G ∪ I.part S i := by
        ext j
        simp [Instance.restrictAgents, Instance.part]
        tauto
      have hrest : I.restrictAgents S G ⊆ I.rest S i := by
        intro j hj
        obtain ⟨hj, hown⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj, fun he => hi (he ▸ hown)⟩
      have hr : I.rest S i ∪ I.part S i = S := by
        ext j
        simp [Instance.rest, Instance.part]
        tauto
      have hs := diminishing hI.1.2.1 hsub hrest (I.part S i)
      rw [hr] at hs
      have ht := diminishing hI.1.2.1 hsub
        (show Sd ⊆ Sd ∪ I.restrictAgents S G from subset_union_left) (I.part S i)
      rw [hstep, ← union_assoc]
      linarith [localGain i]
  have h := combined univ
  rw [show I.restrictAgents S univ = S by simp [Instance.restrictAgents]] at h
  linarith [hI.1.2.1 (show S ⊆ Sd ∪ S from subset_union_right)]
