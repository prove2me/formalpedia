-- Prove2me | solution 1 for RightEntanglement.sec_2_3_confusability_graph
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T11:50:19.262889+00:00
-- url     : https://prove2.me/submissions/d876204f-6cc6-4be0-93be-1227b965310a

import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError

open RightEntanglement

open Classical in
theorem solution (V : Type) [Fintype V] (H : SimpleGraph V) :
    ∃ (O : Type) (_ : Fintype O) (N : Channel V O), confusabilityGraph N = H := by
  classical
  let w : V → Sym2 V → ℝ := fun v o => if v ∈ o ∧ (o = s(v, v) ∨ o ∈ H.edgeSet) then 1 else 0
  have hw0 : ∀ v o, 0 ≤ w v o := fun v o => by simp only [w]; split_ifs <;> norm_num
  have hpos : ∀ v, 0 < ∑ o, w v o := by
    intro v
    have : w v s(v, v) = 1 := by simp [w]
    calc (0:ℝ) < w v s(v, v) := by rw [this]; norm_num
      _ ≤ ∑ o, w v o := Finset.single_le_sum (fun o _ => hw0 v o) (Finset.mem_univ _)
  let N : Channel V (Sym2 V) :=
    { N := fun v o => w v o / ∑ o', w v o'
      nonneg := fun v o => div_nonneg (hw0 v o) (le_of_lt (hpos v))
      sum_one := fun v => by rw [← Finset.sum_div]; exact div_self (ne_of_gt (hpos v)) }
  refine ⟨Sym2 V, inferInstance, N, ?_⟩
  have key : ∀ v u o, 0 < N.N v o * N.N u o ↔ (w v o = 1 ∧ w u o = 1) := by
    intro v u o
    simp only [N]
    have h1 := hpos v; have h2 := hpos u
    constructor
    · intro h
      have ha : w v o ≠ 0 := by intro h0; rw [h0, zero_div, zero_mul] at h; exact lt_irrefl _ h
      have hb : w u o ≠ 0 := by intro h0; rw [h0, zero_div, mul_zero] at h; exact lt_irrefl _ h
      simp only [w] at ha hb ⊢
      constructor
      · split_ifs at ha ⊢ <;> simp_all
      · split_ifs at hb ⊢ <;> simp_all
    · rintro ⟨ha, hb⟩
      rw [ha, hb]; positivity
  ext v u
  simp only [confusabilityGraph, SimpleGraph.fromRel_adj, key]
  constructor
  · rintro ⟨hne, h⟩
    have main : ∀ a b, a ≠ b → (∃ o, w a o = 1 ∧ w b o = 1) → H.Adj a b := by
      intro a b hab ⟨o, ha, hb⟩
      simp only [w] at ha hb
      have h1 : a ∈ o ∧ (o = s(a, a) ∨ o ∈ H.edgeSet) := by
        by_contra hc; rw [if_neg hc] at ha; norm_num at ha
      have h2 : b ∈ o ∧ (o = s(b, b) ∨ o ∈ H.edgeSet) := by
        by_contra hc; rw [if_neg hc] at hb; norm_num at hb
      obtain ⟨ma, ha'⟩ := h1
      obtain ⟨mb, hb'⟩ := h2
      have ho : o = s(a, b) := (Sym2.mem_and_mem_iff hab).mp ⟨ma, mb⟩
      subst ho
      rcases ha' with h | h
      · exfalso; have := Sym2.eq_iff.mp h; tauto
      · exact h
    rcases h with h | h
    · exact main v u hne h
    · exact (main u v (Ne.symm hne) h).symm
  · intro h
    refine ⟨H.ne_of_adj h, Or.inl ⟨s(v, u), ?_, ?_⟩⟩
    · simp [w, h]
    · simp [w, h]

