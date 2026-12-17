-- Prove2me | solution 1 for FairCoreImputations.theorem_11
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:28:03.378351+00:00
-- url     : https://prove2.me/submissions/b15de473-3180-42ae-ad2e-04c87fb7875f

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Definitions.hex_10.hex_fd.Def_FairCoreImputations_MinSpread
import Theorems.hex_c4.hex_ad.Thm_AssignmentGame_CoreLP_core_eq_dual_optimal
import Theorems.hex_aa.hex_5f.Thm_AssignmentGame_CoreLP_coalition_rational_of_dual_feasible

open Finset AssignmentGame.CoreLP FairCoreImputations

namespace FCID11

universe u v

abbrev UU := ULift.{u} (Fin 3)
abbrev VV := ULift.{v} (Fin 4)

def w : Fin 3 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![0, 0, 10, 8], ![0, 0, 6, 4]]

def aw : UU.{u} → VV.{v} → ℝ := fun i j => w i.down j.down

lemma aw_nonneg : ∀ i j, 0 ≤ aw.{u,v} i j := by
  rintro ⟨i⟩ ⟨j⟩; fin_cases i <;> fin_cases j <;> simp [aw, w]

lemma sumU (f : UU.{u} → ℝ) : ∑ i, f i = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [← Equiv.sum_comp Equiv.ulift.symm]; simp [Fin.sum_univ_succ, add_assoc]

lemma sumV (f : VV.{v} → ℝ) : ∑ j, f j = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ + f ⟨3⟩ := by
  rw [← Equiv.sum_comp Equiv.ulift.symm]; simp [Fin.sum_univ_succ, add_assoc]

def p6 : (UU.{u} → ℝ) × (VV.{v} → ℝ) :=
  (fun i => ![1, 6, 2] i.down, fun j => ![0, 0, 4, 2] j.down)

def q5 : (UU.{u} → ℝ) × (VV.{v} → ℝ) :=
  (fun i => ![1, 5, 1] i.down, fun j => ![0, 0, 5, 3] j.down)

lemma df_p6 : DualFeasible aw.{u,v} p6 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i⟩; fin_cases i <;> simp [p6]
  · rintro ⟨j⟩; fin_cases j <;> simp [p6]
  · rintro ⟨i⟩ ⟨j⟩; fin_cases i <;> fin_cases j <;> simp [p6, aw, w] <;> norm_num

lemma df_q5 : DualFeasible aw.{u,v} q5 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i⟩; fin_cases i <;> simp [q5]
  · rintro ⟨j⟩; fin_cases j <;> simp [q5]
  · rintro ⟨i⟩ ⟨j⟩; fin_cases i <;> fin_cases j <;> simp [q5, aw, w] <;> norm_num

lemma tot_p6 : ∑ i, (p6.{u,v}).1 i + ∑ j, (p6.{u,v}).2 j = 15 := by
  rw [sumU, sumV]; simp [p6]; norm_num

lemma tot_q5 : ∑ i, (q5.{u,v}).1 i + ∑ j, (q5.{u,v}).2 j = 15 := by
  rw [sumU, sumV]; simp [q5]; norm_num

/-- max matching 1 -/
def P1 : Finset (UU.{u} × VV.{v}) := {(⟨0⟩, ⟨0⟩), (⟨1⟩, ⟨2⟩), (⟨2⟩, ⟨3⟩)}
/-- max matching 2 -/
def P2 : Finset (UU.{u} × VV.{v}) := {(⟨0⟩, ⟨1⟩), (⟨1⟩, ⟨3⟩), (⟨2⟩, ⟨2⟩)}

lemma P1_match : IsMatching (univ : Finset UU.{u}) (univ : Finset VV.{v}) P1 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold P1 <;> decide

lemma P2_match : IsMatching (univ : Finset UU.{u}) (univ : Finset VV.{v}) P2 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold P2 <;> decide

lemma P1_weight : ∑ p ∈ (P1.{u,v}), aw p.1 p.2 = 15 := by
  simp [P1, aw, w]; norm_num

lemma P2_weight : ∑ p ∈ (P2.{u,v}), aw p.1 p.2 = 15 := by
  simp [P2, aw, w]; norm_num

lemma worth_eq : worth aw.{u,v} univ univ = 15 := by
  apply le_antisymm
  · have := coalition_rational_of_dual_feasible aw aw_nonneg p6 df_p6 univ univ
    rw [tot_p6] at this; exact this
  · rw [← P1_weight]
    unfold worth
    have hm : P1.{u,v} ∈ matchings (univ : Finset UU.{u}) (univ : Finset VV.{v}) := by
      simp only [matchings, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, P1_match⟩
    exact Finset.le_sup' (fun P : Finset (UU.{u} × VV.{v}) => ∑ p ∈ P, aw p.1 p.2) hm


section general
variable {U V : Type*} [Fintype U] [Fintype V]

lemma mem_core_of (a : U → V → ℝ) (ha : ∀ i j, 0 ≤ a i j) (p : (U → ℝ) × (V → ℝ))
    (hp : DualFeasible a p) (htot : ∑ i, p.1 i + ∑ j, p.2 j = worth a univ univ) : p ∈ core a :=
  ⟨htot, fun A B => coalition_rational_of_dual_feasible a ha p hp A B⟩

lemma df_of_core (a : U → V → ℝ) (ha : ∀ i j, 0 ≤ a i j) (p : (U → ℝ) × (V → ℝ))
    (h : p ∈ core a) : DualFeasible a p := by
  rw [core_eq_dual_optimal a ha] at h; exact h.1

lemma mem_edges (a : U → V → ℝ) (e : U × V) : e ∈ edges a ↔ 0 < a e.1 e.2 := by
  simp [edges]

lemma essential_of_pos (a : U → V → ℝ) (ha : ∀ i j, 0 ≤ a i j) (p : (U → ℝ) × (V → ℝ))
    (hp : DualFeasible a p) (htot : ∑ i, p.1 i + ∑ j, p.2 j = worth a univ univ)
    (x : U ⊕ V) (hx : 0 < profit p x) : IsEssential a x := by
  classical
  intro P hP
  obtain ⟨hPm, -, hPw⟩ := hP
  by_contra hnc
  have hcov : ∀ e ∈ P, x ≠ Sum.inl e.1 ∧ x ≠ Sum.inr e.2 := by
    intro e he
    exact ⟨fun h => hnc ⟨e, he, Or.inl h⟩, fun h => hnc ⟨e, he, Or.inr h⟩⟩
  cases x with
  | inl i =>
    have hm : P ∈ matchings (univ.erase i) (univ : Finset V) := by
      simp only [matchings, Finset.mem_filter, Finset.mem_powerset]
      have hsub : P ⊆ (univ.erase i) ×ˢ (univ : Finset V) := by
        intro e he
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h; exact (hcov e he).1 (by rw [h])
      exact ⟨hsub, hsub, hPm.2.1, hPm.2.2⟩
    have h1 : weight a P ≤ worth a (univ.erase i) univ :=
      Finset.le_sup' (fun P : Finset (U × V) => ∑ p ∈ P, a p.1 p.2) hm
    have h2 := coalition_rational_of_dual_feasible a ha p hp (univ.erase i) univ
    have h3 := Finset.sum_erase_add (univ : Finset U) p.1 (Finset.mem_univ i)
    simp only [profit, Sum.elim_inl] at hx
    linarith
  | inr j =>
    have hm : P ∈ matchings (univ : Finset U) (univ.erase j) := by
      simp only [matchings, Finset.mem_filter, Finset.mem_powerset]
      have hsub : P ⊆ (univ : Finset U) ×ˢ (univ.erase j) := by
        intro e he
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        intro h; exact (hcov e he).2 (by rw [h])
      exact ⟨hsub, hsub, hPm.2.1, hPm.2.2⟩
    have h1 : weight a P ≤ worth a univ (univ.erase j) :=
      Finset.le_sup' (fun P : Finset (U × V) => ∑ p ∈ P, a p.1 p.2) hm
    have h2 := coalition_rational_of_dual_feasible a ha p hp univ (univ.erase j)
    have h3 := Finset.sum_erase_add (univ : Finset V) p.2 (Finset.mem_univ j)
    simp only [profit, Sum.elim_inr] at hx
    linarith

end general

lemma p6_core : p6.{u,v} ∈ core aw.{u,v} :=
  mem_core_of _ aw_nonneg _ df_p6 (by rw [tot_p6, worth_eq])

lemma q5_core : q5.{u,v} ∈ core aw.{u,v} :=
  mem_core_of _ aw_nonneg _ df_q5 (by rw [tot_q5, worth_eq])

lemma edges_eq : edges aw.{u,v} = P1 ∪ P2 := by
  ext ⟨⟨i⟩, ⟨j⟩⟩
  rw [mem_edges]
  fin_cases i <;> fin_cases j <;> simp [aw, w, P1, P2]

lemma P1_max : IsMaxWeightMatching aw.{u,v} P1 :=
  ⟨P1_match, by rw [edges_eq]; exact Finset.subset_union_left, by
    rw [worth_eq]; exact P1_weight⟩

lemma P2_max : IsMaxWeightMatching aw.{u,v} P2 :=
  ⟨P2_match, by rw [edges_eq]; exact Finset.subset_union_right, by
    rw [worth_eq]; exact P2_weight⟩

lemma tight_eq : tightCore aw.{u,v} = P1 ∪ P2 := by
  ext e
  simp only [tightCore, Finset.mem_filter]
  constructor
  · rintro ⟨h, -⟩; rwa [edges_eq] at h
  · intro h
    refine ⟨by rw [edges_eq]; exact h, ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact ⟨P1, P1_max, h⟩
    · exact ⟨P2, P2_max, h⟩

/-- the essential agents -/
abbrev ess (x : UU.{u} ⊕ VV.{v}) : Prop := x ≠ Sum.inr ⟨0⟩ ∧ x ≠ Sum.inr ⟨1⟩

lemma essential_iff (x : UU.{u} ⊕ VV.{v}) : IsEssential aw x ↔ ess x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      obtain ⟨e, he, h'⟩ := h P2 P2_max
      revert e; unfold P2; decide
    · rintro rfl
      obtain ⟨e, he, h'⟩ := h P1 P1_max
      revert e; unfold P1; decide
  · rintro ⟨h0, h1⟩
    apply essential_of_pos aw aw_nonneg p6 df_p6 (by rw [tot_p6, worth_eq])
    rcases x with ⟨i⟩ | ⟨j⟩
    · fin_cases i <;> simp [profit, p6]
    · fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl h1
      · simp [profit, p6]
      · simp [profit, p6]


def CF : Finset (UU.{u} ⊕ VV.{v}) := {Sum.inl ⟨1⟩, Sum.inl ⟨2⟩, Sum.inr ⟨2⟩, Sum.inr ⟨3⟩}

lemma adj_iff (x y : UU.{u} ⊕ VV.{v}) : (graphOf (P1 ∪ P2)).Adj x y ↔
    x ≠ y ∧ ((∃ e ∈ P1 ∪ P2, x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
      (∃ e ∈ P1 ∪ P2, y = Sum.inl e.1 ∧ x = Sum.inr e.2)) := by
  simp only [graphOf, SimpleGraph.fromRel_adj]

lemma adj_CF : ∀ x y : UU.{u} ⊕ VV.{v}, (x ≠ y ∧ ((∃ e ∈ P1 ∪ P2, x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
      (∃ e ∈ P1 ∪ P2, y = Sum.inl e.1 ∧ x = Sum.inr e.2))) → (x ∈ CF ↔ y ∈ CF) := by
  unfold P1 P2 CF; decide

lemma reach_CF {x y : UU.{u} ⊕ VV.{v}} (h : (graphOf (P1 ∪ P2)).Reachable x y) :
    (x ∈ CF ↔ y ∈ CF) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (adj_CF _ _ ((adj_iff _ _).1 hadj)).trans ih

lemma adj_of {x y : UU.{u} ⊕ VV.{v}} (h : x ≠ y ∧ ((∃ e ∈ P1 ∪ P2, x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
      (∃ e ∈ P1 ∪ P2, y = Sum.inl e.1 ∧ x = Sum.inr e.2))) : (graphOf (P1 ∪ P2)).Reachable x y :=
  ((adj_iff x y).2 h).reachable

lemma reach_C : ∀ y ∈ CF.{u,v}, (graphOf (P1 ∪ P2)).Reachable (Sum.inl ⟨1⟩) y := by
  have h12 : (graphOf (P1.{u,v} ∪ P2)).Reachable (Sum.inl ⟨1⟩) (Sum.inr ⟨2⟩) :=
    adj_of (by unfold P1 P2; decide)
  have h13 : (graphOf (P1.{u,v} ∪ P2)).Reachable (Sum.inl ⟨1⟩) (Sum.inr ⟨3⟩) :=
    adj_of (by unfold P1 P2; decide)
  have h22 : (graphOf (P1.{u,v} ∪ P2)).Reachable (Sum.inr ⟨2⟩) (Sum.inl ⟨2⟩) :=
    adj_of (by unfold P1 P2; decide)
  intro y hy
  simp only [CF, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact h12.trans h22
  · exact h12
  · exact h13

lemma reach_S : ∀ y : UU.{u} ⊕ VV.{v}, y ∉ CF → (graphOf (P1 ∪ P2)).Reachable (Sum.inl ⟨0⟩) y := by
  have h0 : (graphOf (P1.{u,v} ∪ P2)).Reachable (Sum.inl ⟨0⟩) (Sum.inr ⟨0⟩) :=
    adj_of (by unfold P1 P2; decide)
  have h1 : (graphOf (P1.{u,v} ∪ P2)).Reachable (Sum.inl ⟨0⟩) (Sum.inr ⟨1⟩) :=
    adj_of (by unfold P1 P2; decide)
  rintro (⟨i⟩ | ⟨j⟩) hy
  · fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact absurd (by unfold CF; decide) hy
    · exact absurd (by unfold CF; decide) hy
  · fin_cases j
    · exact h0
    · exact h1
    · exact absurd (by unfold CF; decide) hy
    · exact absurd (by unfold CF; decide) hy

lemma comp_eq (x : UU.{u} ⊕ VV.{v}) :
    compOf (P1 ∪ P2) x = {y | (x ∈ CF ↔ y ∈ CF)} := by
  ext y
  simp only [compOf, Set.mem_setOf_eq]
  constructor
  · exact reach_CF
  · intro h
    by_cases hx : x ∈ CF
    · have hy := h.1 hx
      exact (reach_C x hx).symm.trans (reach_C y hy)
    · have hy : y ∉ CF := fun hy => hx (h.2 hy)
      exact (reach_S x hx).symm.trans (reach_S y hy)

lemma comp_C {x : UU.{u} ⊕ VV.{v}} (hx : x ∈ CF) : compOf (P1 ∪ P2) x = {y | y ∈ CF} := by
  rw [comp_eq]; ext y; simp [hx]

lemma comp_S {x : UU.{u} ⊕ VV.{v}} (hx : x ∉ CF) : compOf (P1 ∪ P2) x = {y | y ∉ CF} := by
  rw [comp_eq]; ext y; simp [hx]

lemma core_star (p : (UU.{u} → ℝ) × (VV.{v} → ℝ)) (hp : p ∈ core aw) :
    p.1 ⟨0⟩ = 1 ∧ p.2 ⟨0⟩ = 0 ∧ p.2 ⟨1⟩ = 0 := by
  have hdf := df_of_core aw aw_nonneg p hp
  have htot := hp.1
  rw [worth_eq, sumU, sumV] at htot
  obtain ⟨hu, hv, ha⟩ := hdf
  have e00 := ha ⟨0⟩ ⟨0⟩
  have e01 := ha ⟨0⟩ ⟨1⟩
  have e12 := ha ⟨1⟩ ⟨2⟩
  have e23 := ha ⟨2⟩ ⟨3⟩
  simp [aw, w] at e00 e01 e12 e23
  have := hu ⟨0⟩; have := hu ⟨1⟩; have := hu ⟨2⟩
  have := hv ⟨0⟩; have := hv ⟨1⟩; have := hv ⟨2⟩; have := hv ⟨3⟩
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma fund_iff (x : UU.{u} ⊕ VV.{v}) :
    IsFundamentalComponent aw (h0Component aw x) ↔ x ∈ CF := by
  unfold h0Component
  rw [tight_eq]
  constructor
  · intro hf
    by_contra hx
    apply hf
    rw [comp_S hx]
    intro p hp q hq y hy
    simp only [Set.mem_setOf_eq] at hy
    have h1 := core_star p hp
    have h2 := core_star q hq
    rcases y with ⟨i⟩ | ⟨j⟩
    · fin_cases i
      · simp [profit, h1.1, h2.1]
      · exact absurd (by unfold CF; decide) hy
      · exact absurd (by unfold CF; decide) hy
    · fin_cases j
      · simp [profit, h1.2.1, h2.2.1]
      · simp [profit, h1.2.2, h2.2.2]
      · exact absurd (by unfold CF; decide) hy
      · exact absurd (by unfold CF; decide) hy
  · intro hx hu
    rw [comp_C hx] at hu
    have := hu p6 p6_core q5 q5_core (Sum.inl ⟨1⟩) (by unfold CF; decide)
    simp [profit, p6, q5] at this


/-! ### extreme values on the 2x2 component -/

lemma CF_cases {y : UU.{u} ⊕ VV.{v}} (hy : y ∈ CF) :
    y = Sum.inl ⟨1⟩ ∨ y = Sum.inl ⟨2⟩ ∨ y = Sum.inr ⟨2⟩ ∨ y = Sum.inr ⟨3⟩ := by
  simpa [CF] using hy

lemma CF_ess {y : UU.{u} ⊕ VV.{v}} (hy : y ∈ CF) : IsEssential aw y := by
  rw [essential_iff]
  rcases CF_cases hy with rfl | rfl | rfl | rfl <;> decide

lemma ext_up (m : ℝ) : IsExtremeValue .up aw.{u,v} p6 {y | y ∈ CF} m ↔ m = 2 := by
  constructor
  · rintro ⟨⟨x, hx, -, hpx⟩, hall⟩
    have h2 := hall (Sum.inl ⟨2⟩) (by show _ ∈ CF; unfold CF; decide) (CF_ess (by unfold CF; decide))
    simp [Dir.sgn, profit, p6] at h2
    rcases CF_cases hx with rfl | rfl | rfl | rfl <;> simp [profit, p6] at hpx <;> linarith
  · rintro rfl
    refine ⟨⟨Sum.inl ⟨2⟩, by show _ ∈ CF; unfold CF; decide, CF_ess (by unfold CF; decide),
      by simp [profit, p6]⟩, ?_⟩
    intro y hy _
    rcases CF_cases hy with rfl | rfl | rfl | rfl <;> simp [Dir.sgn, profit, p6] <;> norm_num

lemma ext_down (m : ℝ) : IsExtremeValue .down aw.{u,v} p6 {y | y ∈ CF} m ↔ m = 6 := by
  constructor
  · rintro ⟨⟨x, hx, -, hpx⟩, hall⟩
    have h2 := hall (Sum.inl ⟨1⟩) (by show _ ∈ CF; unfold CF; decide) (CF_ess (by unfold CF; decide))
    simp [Dir.sgn, profit, p6] at h2
    rcases CF_cases hx with rfl | rfl | rfl | rfl <;> simp [profit, p6] at hpx <;> linarith
  · rintro rfl
    refine ⟨⟨Sum.inl ⟨1⟩, by show _ ∈ CF; unfold CF; decide, CF_ess (by unfold CF; decide),
      by simp [profit, p6]⟩, ?_⟩
    intro y hy _
    rcases CF_cases hy with rfl | rfl | rfl | rfl <;> simp [Dir.sgn, profit, p6] <;> norm_num

lemma fullyRep_up : IsFullyRepaired .up aw.{u,v} p6 {y | y ∈ CF} := by
  refine ⟨⟨2, (ext_up 2).2 rfl, Sum.inl ⟨2⟩, by show _ ∈ CF; unfold CF; decide, rfl,
    CF_ess (by unfold CF; decide), by simp [profit, p6]⟩,
    ⟨2, (ext_up 2).2 rfl, Sum.inr ⟨3⟩, by show _ ∈ CF; unfold CF; decide, rfl,
    CF_ess (by unfold CF; decide), by simp [profit, p6]⟩⟩

lemma extOn_down_left : ExtremeOn .down aw.{u,v} p6 {y | y ∈ CF} .left :=
  ⟨6, (ext_down 6).2 rfl, Sum.inl ⟨1⟩, by show _ ∈ CF; unfold CF; decide, rfl,
    CF_ess (by unfold CF; decide), by simp [profit, p6]⟩

lemma not_extOn_down_right : ¬ ExtremeOn .down aw.{u,v} p6 {y | y ∈ CF} .right := by
  rintro ⟨m, hm, x, hx, hside, -, hpx⟩
  rw [ext_down] at hm; subst hm
  rcases CF_cases hx with rfl | rfl | rfl | rfl
  · simp [sideOf] at hside
  · simp [sideOf] at hside
  · simp [profit, p6] at hpx
  · simp [profit, p6] at hpx

lemma no_legit (d : Dir) (s : AlgState UU.{u} VV.{v}) (e : UU.{u} × VV.{v}) (z z' : UU.{u} ⊕ VV.{v}) :
    ¬ IsLegitimate d aw s e z z' := by
  rintro ⟨-, he, hnt, -⟩
  rw [edges_eq] at he; rw [tight_eq] at hnt
  exact hnt he

/-! ### the run -/

noncomputable def stInit : UU.{u} ⊕ VV.{v} → Status := fun x => if x ∈ CF then .bin else .frozen

noncomputable def S (c : ℝ) : AlgState UU.{u} VV.{v} :=
  ⟨p6, c, tightCore aw, stInit, ∅⟩

lemma S_comp (c : ℝ) (x : UU.{u} ⊕ VV.{v}) :
    (S c).comp x = if x ∈ CF then {y | y ∈ CF} else {y | y ∉ CF} := by
  unfold AlgState.comp S; simp only
  rw [tight_eq]
  split_ifs with h
  · exact comp_C h
  · exact comp_S h

lemma S_init : IsInitial .up aw.{u,v} (S 1) := by
  refine ⟨p6_core, ⟨⟨Sum.inl ⟨0⟩, Set.mem_univ _, by rw [essential_iff]; decide,
    by simp [S, profit, p6]⟩, ?_⟩, rfl, rfl, ?_⟩
  · intro y _ hy
    rw [essential_iff] at hy
    simp only [S, Dir.sgn, one_mul]
    rcases y with ⟨i⟩ | ⟨j⟩
    · fin_cases i <;> simp [profit, p6] <;> norm_num
    · fin_cases j
      · exact absurd rfl hy.1
      · exact absurd rfl hy.2
      · simp [profit, p6]
      · simp [profit, p6]
  · intro x
    rw [fund_iff]
    constructor
    · intro h; simp [S, stInit, h]
    · intro h; simp [S, stInit, h]

lemma S_anyEvent (c : ℝ) : AnyEvent .up aw.{u,v} (S c) ↔ c = 2 := by
  constructor
  · rintro (⟨x, hx, hm⟩ | ⟨x, hx, -⟩ | ⟨e, z, z', hl⟩)
    · by_cases hxc : x ∈ CF
      · rw [S_comp, if_pos hxc] at hm
        simp only [S] at hm
        exact ((ext_up c).1 hm)
      · simp [S, stInit, hxc] at hx
    · by_cases hxc : x ∈ CF <;> simp [S, stInit, hxc] at hx
    · exact absurd hl (no_legit _ _ _ _ _)
  · rintro rfl
    left
    refine ⟨Sum.inl ⟨2⟩, by simp [S, stInit]; unfold CF; decide, ?_⟩
    rw [S_comp, if_pos (by unfold CF; decide)]
    exact (ext_up 2).2 rfl

lemma rate_S (c : ℝ) (x : UU.{u} ⊕ VV.{v}) : rate .up aw (S c) x = 0 := by
  unfold rate
  have : (S c).status x ≠ .active := by
    by_cases h : x ∈ CF <;> simp [S, stInit, h]
  simp [this]

lemma adv_S (c δ : ℝ) : advanceBy .up aw.{u,v} (S c) δ = S (c + δ) := by
  unfold advanceBy
  simp only [rate_S, zero_mul, add_zero, Dir.sgn, one_mul]
  rfl

lemma step01 : LeximinStep aw.{u,v} (S 1) (S 2) := by
  have h := Step.advance (d := .up) (a := aw.{u,v}) (stop := fun _ => False) (S 1) 1
    ⟨Sum.inl ⟨1⟩, Or.inl (by simp [S, stInit]; unfold CF; decide)⟩
    (by rw [S_anyEvent]; norm_num) (by simp) one_pos
    (by
      intro δ' hδ'
      rw [adv_S, S_anyEvent]
      refine ⟨?_, by simp⟩
      intro h; linarith [hδ'.2])
    (by left; rw [adv_S, S_anyEvent]; norm_num)
  rw [adv_S] at h
  norm_num at h
  exact h


lemma not_ends_S : ¬ EndsEpoch (S.{u,v} 1) (S 2) := by
  rintro ⟨x, h1, h2⟩
  simp only [S] at h1 h2
  rcases h1 with h | h <;> rcases h2 with h' | h' <;> rw [h] at h' <;> cases h'

noncomputable def s2 : AlgState UU.{u} VV.{v} := activateComp (S 2) (Sum.inl ⟨2⟩)

lemma inl2_CF : (Sum.inl ⟨2⟩ : UU.{u} ⊕ VV.{v}) ∈ CF := by unfold CF; decide
lemma inl1_CF : (Sum.inl ⟨1⟩ : UU.{u} ⊕ VV.{v}) ∈ CF := by unfold CF; decide

lemma s2_status (y : UU.{u} ⊕ VV.{v}) : s2.status y = if y ∈ CF then .active else .frozen := by
  unfold s2 activateComp setStatus
  simp only
  rw [S_comp, if_pos inl2_CF]
  by_cases h : y ∈ CF <;> simp [h, S, stInit]

lemma step12 : LeximinStep aw.{u,v} (S 2) s2 := by
  apply Step.activate (S 2) (Sum.inl ⟨2⟩)
  · simp [S, stInit, inl2_CF]
  · rw [S_comp, if_pos inl2_CF]; exact (ext_up 2).2 rfl

lemma not_ends_12 : ¬ EndsEpoch (S.{u,v} 2) s2 := by
  rintro ⟨x, h1, h2⟩
  rw [s2_status] at h2
  by_cases hx : x ∈ CF
  · rw [if_pos hx] at h2; rcases h2 with h | h <;> cases h
  · simp [S, stInit, hx] at h1

lemma s2_comp : s2.{u,v}.comp (Sum.inl ⟨2⟩) = {y | y ∈ CF} := by
  have : s2.{u,v}.comp (Sum.inl ⟨2⟩) = (S 2).comp (Sum.inl ⟨2⟩) := rfl
  rw [this, S_comp, if_pos inl2_CF]

noncomputable def s3 : AlgState UU.{u} VV.{v} := finishRepaired .up aw s2 (Sum.inl ⟨2⟩)

lemma step23 : LeximinStep aw.{u,v} s2 s3 := by
  apply Step.repaired s2 (Sum.inl ⟨2⟩)
  · rw [s2_status, if_pos inl2_CF]
  · rw [s2_comp]; exact fullyRep_up

lemma s3_pay : s3.{u,v}.pay = p6 := rfl
lemma s3_clock : s3.{u,v}.clock = 2 := rfl

lemma ends_23 : EndsEpoch s2.{u,v} s3 := by
  refine ⟨Sum.inl ⟨2⟩, Or.inr (by rw [s2_status, if_pos inl2_CF]), Or.inr ?_⟩
  have hmem : (Sum.inl ⟨2⟩ : UU.{u} ⊕ VV.{v}) ∈ minSub1 .up aw s2 (s2.comp (Sum.inl ⟨2⟩)) := by
    unfold minSub1 minSubtree
    apply Set.subset_sInter (fun X hX => hX.1)
    left
    refine ⟨?_, ?_⟩
    · exact SimpleGraph.Reachable.refl _
    · show _ ∈ (S 2).root ∪ (S 2).comp (Sum.inl ⟨2⟩)
      exact Or.inr (SimpleGraph.Reachable.refl _)
  unfold s3 finishRepaired cleanup setStatus
  simp only
  rw [if_pos hmem]

noncomputable def T0 : AlgState UU.{u} VV.{v} := ⟨p6, 6, tightCore aw, stInit, ∅⟩

lemma T0_comp (x : UU.{u} ⊕ VV.{v}) :
    T0.comp x = if x ∈ CF then {y | y ∈ CF} else {y | y ∉ CF} := S_comp 6 x

lemma T0_init : IsInitial .down aw.{u,v} T0 := by
  refine ⟨p6_core, ⟨⟨Sum.inl ⟨1⟩, Set.mem_univ _, by rw [essential_iff]; decide,
    by simp [T0, profit, p6]⟩, ?_⟩, rfl, rfl, ?_⟩
  · intro y _ _
    simp only [T0, Dir.sgn]
    rcases y with ⟨i⟩ | ⟨j⟩
    · fin_cases i <;> simp [profit, p6] <;> norm_num
    · fin_cases j <;> simp [profit, p6] <;> norm_num
  · intro x
    rw [fund_iff]
    constructor
    · intro h; simp [T0, stInit, h]
    · intro h; simp [T0, stInit, h]

noncomputable def T1 : AlgState UU.{u} VV.{v} := activateComp T0 (Sum.inl ⟨1⟩)

lemma T1_status (y : UU.{u} ⊕ VV.{v}) : T1.status y = if y ∈ CF then .active else .frozen := by
  unfold T1 activateComp setStatus
  simp only
  rw [T0_comp, if_pos inl1_CF]
  by_cases h : y ∈ CF <;> simp [h, T0, stInit]

lemma T1_comp (x : UU.{u} ⊕ VV.{v}) :
    T1.comp x = if x ∈ CF then {y | y ∈ CF} else {y | y ∉ CF} := S_comp 6 x

lemma T1_pay : T1.{u,v}.pay = p6 := rfl

lemma step_T01 (α : ℝ) : Step .down aw.{u,v} (FloorHit aw α) T0 T1 := by
  apply Step.activate T0 (Sum.inl ⟨1⟩)
  · simp [T0, stInit, inl1_CF]
  · rw [T0_comp, if_pos inl1_CF]; exact (ext_down 6).2 rfl

lemma not_ends_T01 : ¬ EndsEpoch (T0.{u,v}) T1 := by
  rintro ⟨x, h1, h2⟩
  rw [T1_status] at h2
  by_cases hx : x ∈ CF
  · rw [if_pos hx] at h2; rcases h2 with h | h <;> cases h
  · simp [T0, stInit, hx] at h1

lemma T1_noevent : ¬ AnyEvent .down aw.{u,v} T1 := by
  rintro (⟨x, hx, -⟩ | ⟨x, hx, hf⟩ | ⟨e, z, z', hl⟩)
  · rw [T1_status] at hx; split_ifs at hx
  · rw [T1_status] at hx
    by_cases hxc : x ∈ CF
    · rw [T1_comp, if_pos hxc, T1_pay] at hf
      exact not_extOn_down_right hf.2
    · rw [if_neg hxc] at hx; cases hx
  · exact no_legit _ _ _ _ _ hl

lemma T1_floor : FloorHit aw.{u,v} 2 T1 := by
  refine ⟨Sum.inl ⟨2⟩, by rw [T1_status, if_pos inl2_CF], CF_ess inl2_CF, ?_, by
    simp [T1_pay, profit, p6]⟩
  have hext : ExtremeOnlyOn .down aw T1.pay (T1.comp (Sum.inl ⟨2⟩)) (sideOf (Sum.inl ⟨2⟩ : UU.{u} ⊕ VV.{v})) := by
    rw [T1_comp, if_pos inl2_CF, T1_pay]
    exact ⟨extOn_down_left, not_extOn_down_right⟩
  have hc : T1.status (Sum.inl ⟨2⟩) = .active ∧ IsEssential aw (Sum.inl ⟨2⟩) :=
    ⟨by rw [T1_status, if_pos inl2_CF], CF_ess inl2_CF⟩
  unfold rate
  rw [if_pos hc, if_pos hext]
  simp [Dir.sgn]

/-! ### spreads -/

lemma ess_set : {q : UU.{u} ⊕ VV.{v} | IsEssential aw q} = {q | ess q} := by
  ext q; simp only [Set.mem_setOf_eq, essential_iff]

lemma spread_p6 : spread aw.{u,v} p6 = 5 := by
  unfold spread
  rw [ess_set]
  have hS : IsGreatest (profit p6 '' {q : UU.{u} ⊕ VV.{v} | ess q}) 6 := by
    refine ⟨⟨Sum.inl ⟨1⟩, by decide, by simp [profit, p6]⟩, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    rcases y with ⟨i⟩ | ⟨j⟩
    · fin_cases i <;> simp [profit, p6] <;> norm_num
    · fin_cases j <;> simp [profit, p6] <;> norm_num
  have hI : IsLeast (profit p6 '' {q : UU.{u} ⊕ VV.{v} | ess q}) 1 := by
    refine ⟨⟨Sum.inl ⟨0⟩, by decide, by simp [profit, p6]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases y with ⟨i⟩ | ⟨j⟩
    · fin_cases i <;> simp [profit, p6] <;> norm_num
    · fin_cases j
      · exact absurd rfl hy.1
      · exact absurd rfl hy.2
      · simp [profit, p6]
      · simp [profit, p6]
  rw [hS.csSup_eq, hI.csInf_eq]; norm_num

lemma spread_q5 : spread aw.{u,v} q5 = 4 := by
  unfold spread
  rw [ess_set]
  have hS : IsGreatest (profit q5 '' {q : UU.{u} ⊕ VV.{v} | ess q}) 5 := by
    refine ⟨⟨Sum.inl ⟨1⟩, by decide, by simp [profit, q5]⟩, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    rcases y with ⟨i⟩ | ⟨j⟩
    · fin_cases i <;> simp [profit, q5] <;> norm_num
    · fin_cases j <;> simp [profit, q5] <;> norm_num
  have hI : IsLeast (profit q5 '' {q : UU.{u} ⊕ VV.{v} | ess q}) 1 := by
    refine ⟨⟨Sum.inl ⟨0⟩, by decide, by simp [profit, q5]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases y with ⟨i⟩ | ⟨j⟩
    · fin_cases i <;> simp [profit, q5] <;> norm_num
    · fin_cases j
      · exact absurd rfl hy.1
      · exact absurd rfl hy.2
      · simp [profit, q5]
      · simp [profit, q5]
  rw [hS.csSup_eq, hI.csInf_eq]; norm_num

lemma not_minSpread : ¬ IsMinSpreadCore aw.{u,v} p6 := by
  rintro ⟨-, h⟩
  have := h q5 q5_core
  rw [spread_p6, spread_q5] at this
  norm_num at this

end FCID11

open FCID11 in
theorem solution : ¬ (∀ {U V : Type} [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) → ∀ (σ0 : MSState U V), IsMSInitial a σ0 →
    (¬ ∃ f : ℕ → MSState U V, f 0 = σ0 ∧ ∀ n, MinSpreadStep a (f n) (f (n + 1))) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep a) σ0 σ → (¬ ∃ σ', MinSpreadStep a σ σ') →
      σ.IsDone) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep a) σ0 σ → σ.IsDone →
      IsMinSpreadCore a σ.state.pay)) := by
  intro H
  have hreach : Relation.ReflTransGen (MinSpreadStep aw) ⟨.one, S 1⟩ ⟨.done, T1⟩ := by
    have e1 : MinSpreadStep aw ⟨.one, S 1⟩ ⟨.one, S 2⟩ := MinSpreadStep.phase1 _ _ step01 not_ends_S
    have e2 : MinSpreadStep aw ⟨.one, S 2⟩ ⟨.one, s2⟩ := MinSpreadStep.phase1 _ _ step12 not_ends_12
    have e3 : MinSpreadStep aw ⟨.one, s2⟩ ⟨.two s3.clock, T0⟩ :=
      MinSpreadStep.phase1End _ _ _ step23 ends_23 T0_init rfl
    have e4 : MinSpreadStep aw ⟨.two s3.clock, T0⟩ ⟨.two s3.clock, T1⟩ :=
      MinSpreadStep.phase2 _ _ _ (step_T01 _) not_ends_T01
    have e5 : MinSpreadStep aw ⟨.two s3.clock, T1⟩ ⟨.done, T1⟩ :=
      MinSpreadStep.case1 _ _ T1_noevent (by rw [s3_clock]; exact T1_floor)
    exact (((((Relation.ReflTransGen.single e1).tail e2).tail e3).tail e4).tail e5)
  have := (H aw aw_nonneg ⟨.one, S 1⟩ ⟨rfl, S_init⟩).2.2 ⟨.done, T1⟩ hreach trivial
  exact not_minSpread this


