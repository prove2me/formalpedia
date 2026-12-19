-- Prove2me | solution 1 for ReputationExit.chain_store_standing_assumption_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:18:05.072744+00:00
-- url     : https://prove2.me/submissions/45f850c7-775c-4a12-b9bc-4bba5064125b

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore

set_option autoImplicit false



namespace ReputationExit.CSAAux

open MeasureTheory Set ReputationExit ReputationExit.ChainStore

variable {δ ε η : ℝ}

instance instFiniteC : Finite ((game δ ε η).C) := by
  show Finite (({0, 1} : Set ℝ))
  exact Set.toFinite _ |>.to_subtype

instance instDiscC : DiscreteTopology ((game δ ε η).C) := inferInstance

lemma memC (c : ℝ) : c ∈ (game δ ε η).C ↔ c = 0 ∨ c = 1 := by
  show c ∈ ({0, 1} : Set ℝ) ↔ _
  simp

lemma inc0 : incumbentOf 0 = .accommodate := by unfold incumbentOf; norm_num
lemma inc1 : incumbentOf 1 = .fight := by unfold incumbentOf; norm_num

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (game δ ε η).Standing ∧ (game δ ε η).Assumption1 := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hη0, hη1⟩ := hη
  refine ⟨⟨⟨(Set.toFinite _).countable, fun i => continuous_of_discreteTopology,
    ⟨1, ?_⟩, continuous_of_discreteTopology, ⟨2, ?_⟩, ?_, ?_, ?_⟩, ?_,
    ⟨min (1 - ε) (η / 2), ?_⟩⟩, ?_⟩
  · intro i a c _
    show |entrantPayoff (a 0) (incumbentOf c)| ≤ 1
    cases a 0 <;> cases incumbentOf c <;> simp [entrantPayoff]
  · intro a c _
    show |incumbentPayoff δ (a 0) (incumbentOf c)| ≤ 2
    cases a 0 <;> cases incumbentOf c <;> simp [incumbentPayoff] <;>
      rw [abs_le] <;> constructor <;> linarith
  · intro a c _
    show 0 ≤ incumbentPayoff δ (a 0) (incumbentOf c)
    cases a 0 <;> cases incumbentOf c <;> simp [incumbentPayoff] <;> linarith
  · intro a c _ y
    show (0 : ℝ) ≤ 1
    norm_num
  · intro c _ y
    exact measurable_const
  · intro a c _
    show ∑ _y : Unit, (1 : ℝ) = 1
    simp
  · refine ⟨lt_min (by linarith) (by linarith), continuous_of_discreteTopology, ?_⟩
    intro a c _
    show 0 < survival ε η (a 0) (incumbentOf c) ∧
      survival ε η (a 0) (incumbentOf c) ≤ 1 - min (1 - ε) (η / 2)
    have h1 := min_le_left (1 - ε) (η / 2)
    have h2 := min_le_right (1 - ε) (η / 2)
    cases a 0 <;> cases incumbentOf c <;> simp only [survival] <;>
      refine ⟨by linarith, by linarith⟩
  · intro a m hm
    constructor
    · ext c
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hc, hmax⟩
        rcases (memC c).1 hc with h | h
        · exact h
        · exfalso
          have := hmax 0 ((memC 0).2 (Or.inl rfl))
          rw [h] at this
          show False
          change survival ε η (a 0) (incumbentOf 0) * (incumbentPayoff δ (a 0) (incumbentOf 0) + m) ≤
            survival ε η (a 0) (incumbentOf 1) * (incumbentPayoff δ (a 0) (incumbentOf 1) + m) at this
          rw [inc0, inc1] at this
          generalize a 0 = b at this
          cases b <;> simp only [survival, incumbentPayoff] at this <;> nlinarith
      · rintro rfl
        refine ⟨(memC 0).2 (Or.inl rfl), fun d hd => ?_⟩
        rcases (memC d).1 hd with h | h
        · rw [h]
        · rw [h]
          change survival ε η (a 0) (incumbentOf 1) * (incumbentPayoff δ (a 0) (incumbentOf 1) + m) ≤
            survival ε η (a 0) (incumbentOf 0) * (incumbentPayoff δ (a 0) (incumbentOf 0) + m)
          rw [inc0, inc1]
          cases a 0 <;> simp only [survival, incumbentPayoff] <;> nlinarith
    · ext c
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hc, hmax⟩
        rcases (memC c).1 hc with h | h
        · exact h
        · exfalso
          have := hmax 0 ((memC 0).2 (Or.inl rfl))
          rw [h] at this
          change incumbentPayoff δ (a 0) (incumbentOf 0) ≤ incumbentPayoff δ (a 0) (incumbentOf 1) at this
          rw [inc0, inc1] at this
          generalize a 0 = b at this
          cases b <;> simp only [incumbentPayoff] at this <;> linarith
      · rintro rfl
        refine ⟨(memC 0).2 (Or.inl rfl), fun d hd => ?_⟩
        rcases (memC d).1 hd with h | h
        · rw [h]
        · rw [h]
          change incumbentPayoff δ (a 0) (incumbentOf 1) ≤ incumbentPayoff δ (a 0) (incumbentOf 0)
          rw [inc0, inc1]
          cases a 0 <;> simp only [incumbentPayoff] <;> linarith

end ReputationExit.CSAAux


open ReputationExit ReputationExit.ChainStore in
theorem solution (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (game δ ε η).Standing ∧ (game δ ε η).Assumption1 :=
  ReputationExit.CSAAux.main δ ε η hδ hε hη
