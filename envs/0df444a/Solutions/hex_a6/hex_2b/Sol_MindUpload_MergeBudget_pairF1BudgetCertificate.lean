-- Prove2me | solution 1 for MindUpload.MergeBudget.pairF1BudgetCertificate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:09:31.698659+00:00
-- url     : https://prove2.me/submissions/b79cfef3-ca7f-494a-8fea-4d77cf25d803

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution {I : Type} [DecidableEq I]
    (pool s : Finset I) (k : ℕ) (a b : I → ℝ) (A B : ℝ)
    (hB : 0 < B) (hb : ∀ i ∈ pool, 0 ≤ b i)
    (hs : s ⊆ pool) (hk : s.card ≤ k) :
    let score := fun t : Finset I => (A + ∑ i ∈ t, a i) / (B + ∑ i ∈ t, b i)
    let r := score s
    let weight := fun i => a i - r * b i
    (∀ t ⊆ pool, t.card ≤ k → score t ≤ r) ↔
    ∃ price : ℝ, 0 ≤ price ∧ (s.card < k → price = 0) ∧
      (∀ i ∈ s, price ≤ weight i) ∧ (∀ j ∈ pool \ s, weight j ≤ price) := by
  intro score r weight
  have hD : ∀ t ⊆ pool, 0 < B + ∑ i ∈ t, b i := fun t ht =>
    add_pos_of_pos_of_nonneg hB (Finset.sum_nonneg fun i hi => hb i (ht hi))
  have hW : ∀ t : Finset I, (∑ i ∈ t, weight i) = (∑ i ∈ t, a i) - r * ∑ i ∈ t, b i := by
    intro t; simp only [weight]; rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hrs : r * (B + ∑ i ∈ s, b i) = A + ∑ i ∈ s, a i := by
    simp only [r, score]; rw [div_mul_cancel₀ _ (hD s hs).ne']
  have key : ∀ t ⊆ pool, (score t ≤ r ↔ (∑ i ∈ t, weight i) ≤ ∑ i ∈ s, weight i) := by
    intro t ht
    show (A + ∑ i ∈ t, a i) / (B + ∑ i ∈ t, b i) ≤ r ↔ _
    rw [div_le_iff₀ (hD t ht), hW, hW]
    constructor <;> intro h <;> nlinarith [hrs]
  constructor
  · intro H
    have H' : ∀ t ⊆ pool, t.card ≤ k → (∑ i ∈ t, weight i) ≤ ∑ i ∈ s, weight i :=
      fun t ht hc => (key t ht).mp (H t ht hc)
    have hrem : ∀ i ∈ s, 0 ≤ weight i := by
      intro i hi
      have h1 := H' (s.erase i) ((Finset.erase_subset i s).trans hs)
        ((Finset.card_erase_le).trans hk)
      rw [← Finset.add_sum_erase s _ hi] at h1
      linarith
    have hswap : ∀ i ∈ s, ∀ j ∈ pool \ s, weight j ≤ weight i := by
      intro i hi j hj
      have hj' := Finset.mem_sdiff.mp hj
      have hjn : j ∉ s.erase i := fun h => hj'.2 (Finset.mem_of_mem_erase h)
      have hsub : insert j (s.erase i) ⊆ pool :=
        Finset.insert_subset hj'.1 ((Finset.erase_subset i s).trans hs)
      have hcard : (insert j (s.erase i)).card ≤ k := by
        rw [Finset.card_insert_of_notMem hjn, Finset.card_erase_of_mem hi]
        have := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      have h1 := H' _ hsub hcard
      rw [Finset.sum_insert hjn] at h1
      rw [← Finset.add_sum_erase s _ hi] at h1
      linarith
    by_cases hlt : s.card < k
    · refine ⟨0, le_refl _, fun _ => rfl, hrem, ?_⟩
      intro j hj
      have hj' := Finset.mem_sdiff.mp hj
      have h1 := H' (insert j s) (Finset.insert_subset hj'.1 hs)
        (by rw [Finset.card_insert_of_notMem hj'.2]; omega)
      rw [Finset.sum_insert hj'.2] at h1
      linarith
    · by_cases hne : (pool \ s).Nonempty
      · refine ⟨max 0 ((pool \ s).sup' hne weight), le_max_left _ _, fun h => absurd h hlt, ?_, ?_⟩
        · intro i hi
          exact max_le (hrem i hi) (Finset.sup'_le _ _ fun j hj => hswap i hi j hj)
        · intro j hj
          exact le_max_of_le_right (Finset.le_sup' weight hj)
      · refine ⟨0, le_refl _, fun _ => rfl, hrem, ?_⟩
        intro j hj; exact absurd ⟨j, hj⟩ hne
  · rintro ⟨p, hp0, hpk, hps, hpo⟩ t ht hc
    rw [key t ht]
    rw [← Finset.sum_inter_add_sum_sdiff t s, ← Finset.sum_inter_add_sum_sdiff s t, Finset.inter_comm s t]
    have l1 : (∑ i ∈ t \ s, weight i) ≤ (t \ s).card • p :=
      Finset.sum_le_card_nsmul _ _ _ fun i hi => by
        have := Finset.mem_sdiff.mp hi; exact hpo i (Finset.mem_sdiff.mpr ⟨ht this.1, this.2⟩)
    have l2 : (s \ t).card • p ≤ (∑ i ∈ s \ t, weight i) :=
      Finset.card_nsmul_le_sum _ _ _ fun i hi => hps i (Finset.mem_sdiff.mp hi).1
    rw [nsmul_eq_mul] at l1 l2
    have l3 : ((t \ s).card : ℝ) * p ≤ ((s \ t).card : ℝ) * p := by
      by_cases hp : p = 0
      · rw [hp]; simp
      · have hsk : s.card = k := by
          by_contra h; exact hp (hpk (by omega))
        have e1 := Finset.card_sdiff_add_card_inter t s
        have e2 := Finset.card_sdiff_add_card_inter s t
        rw [Finset.inter_comm s t] at e2
        have : (t \ s).card ≤ (s \ t).card := by omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hp0
    linarith
