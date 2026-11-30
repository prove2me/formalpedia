-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_step_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:50.670486+00:00
-- url     : https://prove2.me/submissions/a9a3f5d6-7f1a-4b28-b3e0-7ced48cf2f1e

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

open FluidGreedyMatching.CliqueBomb

namespace FLHelp_stepsupp


theorem step_support {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S S' : RunState V) (h : stepLaw G none S S' ≠ 0) :
    (S.1 = ∅ ∧ S' = S) ∨ ∃ v ∈ S.1,
      ((∀ w ∈ S.1, ¬ G.Adj v w) ∧ S' = (S.1.erase v, S.2)) ∨
      ∃ w ∈ S.1, G.Adj v w ∧ S' = ((S.1.erase v).erase w, insert s(v, w) S.2) := by
  classical
  have hm : S' ∈ (stepLaw G none S).support := h
  unfold stepLaw at hm
  split_ifs at hm with hU
  · right
    rw [PMF.mem_support_bind_iff] at hm
    obtain ⟨v, hv, hv2⟩ := hm
    rw [PMF.mem_support_uniformOfFinset_iff] at hv
    refine ⟨v, hv, ?_⟩
    simp only at hv2
    split_ifs at hv2 with hN
    · right
      rw [PMF.support_map] at hv2
      obtain ⟨w, hw, rfl⟩ := hv2
      rw [PMF.mem_support_uniformOfFinset_iff] at hw
      unfold activeNeighbors at hw
      have hw' := hw
      rw [Finset.mem_filter] at hw'
      exact ⟨w, hw'.1, hw'.2, rfl⟩
    · left
      rw [PMF.mem_support_pure_iff] at hv2
      refine ⟨fun w hw hvw => hN ⟨w, ?_⟩, hv2⟩
      unfold activeNeighbors
      simp only [Finset.mem_filter]
      exact ⟨hw, hvw⟩
  · left
    rw [PMF.mem_support_pure_iff] at hm
    exact ⟨Finset.not_nonempty_iff_eq_empty.mp hU, hm⟩



theorem card_filter_close {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (D : Finset ι) (hD : D.card ≤ 2) (h : ∀ i, i ∉ D → (P i ↔ Q i)) :
    |((Finset.univ.filter P).card : ℝ) - (Finset.univ.filter Q).card| ≤ 2 := by
  have h1 : Finset.univ.filter P ⊆ Finset.univ.filter Q ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Finset.mem_union_left _ (by simpa using (h i hiD).1 (by simpa using hi))
  have h2 : Finset.univ.filter Q ⊆ Finset.univ.filter P ∪ D := by
    intro i hi
    by_cases hiD : i ∈ D
    · exact Finset.mem_union_right _ hiD
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Finset.mem_union_left _ (by simpa using (h i hiD).2 (by simpa using hi))
  have c1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have c2 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  rw [abs_le]; constructor
  · have : ((Finset.univ.filter Q).card : ℝ) ≤ (Finset.univ.filter P).card + D.card := by
      exact_mod_cast c2
    have : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    linarith
  · have : ((Finset.univ.filter P).card : ℝ) ≤ (Finset.univ.filter Q).card + D.card := by
      exact_mod_cast c1
    have : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
    linarith

variable {n m : ℕ}

theorem hub_close (U U' : Finset (BombVertex n m)) (v w : BombVertex n m)
    (H : ∀ x, x ≠ v → x ≠ w → (x ∈ U' ↔ x ∈ U)) (c : Fin 4) :
    |(hubClassCount U' c : ℝ) - hubClassCount U c| ≤ 2 := by
  classical
  unfold hubClassCount
  refine card_filter_close _ _ (Finset.univ.filter
    (fun i : Fin n => (Sum.inl (c, i) : BombVertex n m) = v ∨ Sum.inl (c, i) = w)) ?_ ?_
  · have : (Finset.univ.filter
        (fun i : Fin n => (Sum.inl (c, i) : BombVertex n m) = v ∨ Sum.inl (c, i) = w)).card
          ≤ ({v, w} : Finset (BombVertex n m)).card := by
      refine Finset.card_le_card_of_injOn (fun i => Sum.inl (c, i)) ?_ ?_
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact hi
      · intro i _ j _ hij; simpa using hij
    exact this.trans (Finset.card_le_two)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact H _ hi.1 hi.2

theorem pair_close (U U' : Finset (BombVertex n m)) (v w : BombVertex n m)
    (H : ∀ x, x ≠ v → x ≠ w → (x ∈ U' ↔ x ∈ U)) (p q : Bool) :
    |(pairCount U' p q : ℝ) - pairCount U p q| ≤ 2 := by
  classical
  unfold pairCount
  refine card_filter_close _ _ (Finset.univ.filter
    (fun j : Fin m => (Sum.inr ((0 : Fin 2), j) : BombVertex n m) = v ∨
      (Sum.inr ((0 : Fin 2), j) : BombVertex n m) = w ∨
      (Sum.inr ((1 : Fin 2), j) : BombVertex n m) = v ∨
      (Sum.inr ((1 : Fin 2), j) : BombVertex n m) = w)) ?_ ?_
  · refine (Finset.card_le_card_of_injOn (t := ({v, w} : Finset (BombVertex n m)))
      (fun j => if (Sum.inr ((0 : Fin 2), j) : BombVertex n m) = v ∨
        (Sum.inr ((0 : Fin 2), j) : BombVertex n m) = w then Sum.inr ((0 : Fin 2), j)
        else Sum.inr ((1 : Fin 2), j)) ?_ ?_).trans Finset.card_le_two
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      split_ifs with h
      · exact h
      · tauto
    · intro i _ j _ hij
      simp only at hij
      split_ifs at hij <;> simp_all
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    rw [H _ hj.1 hj.2.1, H _ hj.2.2.1 hj.2.2.2]

theorem counts_close (S S' : RunState (BombVertex n m)) (v w : BombVertex n m)
    (H : ∀ x, x ≠ v → x ≠ w → (x ∈ S'.1 ↔ x ∈ S.1))
    (hM : |(S'.2.card : ℝ) - S.2.card| ≤ 2) (i : Fin 8) :
    |bombCounts S' i - bombCounts S i| ≤ 2 := by
  fin_cases i
  · exact hub_close S.1 S'.1 v w H 0
  · exact hub_close S.1 S'.1 v w H 1
  · exact hub_close S.1 S'.1 v w H 2
  · exact hub_close S.1 S'.1 v w H 3
  · exact pair_close S.1 S'.1 v w H true true
  · exact pair_close S.1 S'.1 v w H true false
  · exact pair_close S.1 S'.1 v w H false true
  · exact hM



theorem antX (σ : ℝ) (κ : Bool) (n : ℕ) (i : Fin n) (w : BombVertex n (satellites σ n))
    (h : (doubleBomb σ κ n).Adj (Sum.inl ((2 : Fin 4), i)) w) : w = Sum.inl ((0 : Fin 4), i) := by
  obtain ⟨_, h⟩ := h
  rcases w with ⟨d, j⟩ | ⟨d, j⟩
  · simp only [bombEdge] at h
    rcases h with h | h
    · rcases h with h | h | h | h <;> simp_all
    · rcases h with h | h | h | h
      · obtain ⟨rfl, -, rfl⟩ := h; rfl
      · exact absurd h.2.1 (by decide)
      · exact absurd h.2 (by decide)
      · obtain ⟨-, rfl, h⟩ := h; rcases h with h | h <;> exact absurd h (by decide)
  · simp [bombEdge] at h

theorem antY (σ : ℝ) (κ : Bool) (n : ℕ) (i : Fin n) (w : BombVertex n (satellites σ n))
    (h : (doubleBomb σ κ n).Adj (Sum.inl ((3 : Fin 4), i)) w) : w = Sum.inl ((1 : Fin 4), i) := by
  obtain ⟨_, h⟩ := h
  rcases w with ⟨d, j⟩ | ⟨d, j⟩
  · simp only [bombEdge] at h
    rcases h with h | h
    · rcases h with h | h | h | h <;> simp_all
    · rcases h with h | h | h | h
      · exact absurd h.2.1 (by decide)
      · obtain ⟨rfl, -, rfl⟩ := h; rfl
      · exact absurd h.2 (by decide)
      · obtain ⟨-, rfl, h⟩ := h; rcases h with h | h <;> exact absurd h (by decide)
  · simp [bombEdge] at h


theorem hubant_adj (σ : ℝ) (κ : Bool) (n : ℕ) (i : Fin n) :
    (doubleBomb σ κ n).Adj (Sum.inl ((2 : Fin 4), i)) (Sum.inl ((0 : Fin 4), i)) :=
  ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

theorem hubantY_adj (σ : ℝ) (κ : Bool) (n : ℕ) (i : Fin n) :
    (doubleBomb σ κ n).Adj (Sum.inl ((3 : Fin 4), i)) (Sum.inl ((1 : Fin 4), i)) :=
  ⟨by simp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩

end FLHelp_stepsupp

open FLHelp_stepsupp

theorem solution (σ : ℝ) (κ : Bool) (n : ℕ) :
    BombInv ((Finset.univ, ∅) : RunState (BombVertex n (satellites σ n))) ∧
    ∀ S S' : RunState (BombVertex n (satellites σ n)), BombInv S →
      stepLaw (doubleBomb σ κ n) none S S' ≠ 0 →
      BombInv S' ∧ ∀ i, |bombCounts S' i - bombCounts S i| ≤ 2 := by
  classical
  refine ⟨⟨fun _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _,
    fun e he => absurd he (Finset.notMem_empty e), ?_⟩, ?_⟩
  · simp [Fintype.card_sum, Fintype.card_prod]
  intro S S' hS hstep
  obtain ⟨h1, h2, h3, h4⟩ := hS
  rcases step_support _ S S' hstep with ⟨_, rfl⟩ | ⟨v, hv, ⟨hno, rfl⟩ | ⟨w, hw, hadj, rfl⟩⟩
  · exact ⟨⟨h1, h2, h3, h4⟩, fun i => by simp⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_erase] at hi ⊢
      refine ⟨?_, h1 i hi.2⟩
      rintro hvi
      exact hno _ hi.2 (hvi ▸ hubant_adj σ κ n i)
    · intro i hi
      simp only [Finset.mem_erase] at hi ⊢
      refine ⟨?_, h2 i hi.2⟩
      rintro hvi
      exact hno _ hi.2 (hvi ▸ hubantY_adj σ κ n i)
    · intro e he x hx hx'
      exact h3 e he x hx (Finset.mem_of_mem_erase hx')
    · exact le_trans (by simpa using Finset.card_erase_le) h4
    · intro i
      refine counts_close S _ v v ?_ (by simp) i
      intro x hx _
      simp [Finset.mem_erase, hx]
  · have hvw : v ≠ w := hadj.ne
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_erase] at hi ⊢
      refine ⟨?_, ?_, h1 i hi.2.2⟩
      · rintro hwi
        exact hi.2.1 (antX σ κ n i v (hwi ▸ hadj.symm)).symm
      · rintro hvi
        exact hi.1 (antX σ κ n i w (hvi ▸ hadj)).symm
    · intro i hi
      simp only [Finset.mem_erase] at hi ⊢
      refine ⟨?_, ?_, h2 i hi.2.2⟩
      · rintro hwi
        exact hi.2.1 (antY σ κ n i v (hwi ▸ hadj.symm)).symm
      · rintro hvi
        exact hi.1 (antY σ κ n i w (hvi ▸ hadj)).symm
    · intro e he x hx hx'
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> simp_all
      · exact h3 e he x hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'))
    · have hw' : w ∈ S.1.erase v := Finset.mem_erase.2 ⟨hvw.symm, hw⟩
      have e1 := Finset.card_erase_add_one hv
      have e2 := Finset.card_erase_add_one hw'
      have e3 := Finset.card_insert_le s(v, w) S.2
      simp only
      omega
    · intro i
      refine counts_close S _ v w ?_ ?_ i
      · intro x hx hx'
        simp [Finset.mem_erase, hx, hx']
      · have e3 := Finset.card_insert_le s(v, w) S.2
        have e4 := Finset.card_le_card (Finset.subset_insert s(v, w) S.2)
        simp only
        rw [abs_le]; constructor
        · have : ((S.2.card : ℕ) : ℝ) ≤ (insert s(v, w) S.2).card := by exact_mod_cast e4
          linarith
        · have : (((insert s(v, w) S.2).card : ℕ) : ℝ) ≤ S.2.card + 1 := by exact_mod_cast e3
          linarith
