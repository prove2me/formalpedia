-- Prove2me | solution 1 for MixedEFM.lemma_4_7
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:41.533483+00:00
-- url     : https://prove2.me/submissions/dcfaa05f-39e5-4630-a48d-110f933fa7ae

import Definitions.hex_78.hex_a5.Def_MixedEFM_Algorithm4Execution

open MixedEFM
noncomputable section

private def I : Model Bool (Fin 4) :=
  ⟨fun i g => if g = 3 then (if i then 0 else -4) else -1⟩

private def input : BundleState (Fin 4) := ⟨{{3}}, {0,1,2}⟩

private def alloc : Allocation Bool (Fin 4) := ⟨fun g => decide (g = 0 ∨ g = 2)⟩

private theorem initial : Algorithm2Output I input := by
  classical
  have he : algorithm2Initial I = input := by
    have g : Finset.univ.filter I.IsSubjectiveGood = {3} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      by_cases hx : x = 3 <;> norm_num [I,Model.IsSubjectiveGood,hx]
    have c : Finset.univ.filter I.IsObjectiveChore = {0,1,2} := by
      have hx : ∀ x : Fin 4, x ∈ ({0,1,2} : Finset _) ↔ x ≠ 3 := by decide
      ext x
      rw [Finset.mem_filter, hx]
      by_cases e : x = 3 <;> norm_num [I,Model.IsObjectiveChore,e]
    simp [algorithm2Initial,g,c,input]
  rw [Algorithm2Output,he]
  refine ⟨input,.refl,?_,.refl,?_⟩
  · intro i
    apply (Finset.card_filter_le _ _).trans
    simp [input]
  · intro S hS c hc i
    have hx : c ≠ 3 := by intro e; subst c; exact (by decide : (3 : Fin 4) ∉ input.chores) hc
    simp [input] at hS
    subst S
    cases i <;> norm_num [Model.utility,I,hx]

private def chore (t : Fin 2) (i : Bool) : Option (Fin 4) :=
  if t = 0 then (if i then some 0 else none) else (if i then some 2 else some 1)

private def goods (t : Fin 2) (i : Bool) : Option (Finset (Fin 4)) :=
  if t = 0 ∧ i = false then some {3} else none

private def flow (t : Fin 2) : RoundFlow Bool (Fin 4) :=
  ⟨fun i => (chore t i).map fun c => (c,none)⟩

private def Z (t : Fin 2) : Finset (Fin 4) := if t = 0 then {0,1,2} else {1,2}
private def B (t : Fin 2) : Finset (Finset (Fin 4)) := if t = 0 then {{3}} else ∅
private def count (t : Fin 2) : ℕ := if t = 0 then 1 else 2

private theorem feasible (t : Fin 2) : (flow t).Feasible (Z t) (B t) (count t) 2 := by
  have hu : (flow t).unpaired ≤ 2 := by
    unfold RoundFlow.unpaired
    exact (Finset.card_le_univ _).trans (by decide)
  refine ⟨?_,hu,?_,?_,?_⟩
  · fin_cases t <;> decide
  · intro i c S
    fin_cases t <;> cases i <;> simp [flow,chore,Z] <;> grind
  · intro i j c S T
    fin_cases t <;> cases i <;> cases j <;> simp [flow,chore] <;> grind
  · intro i j c d S
    fin_cases t <;> cases i <;> simp [flow,chore]

private theorem optimal (t : Fin 2) (G : RoundFlow Bool (Fin 4))
    (h : G.Feasible (Z t) (B t) (count t) 2) : G.profit I ≤ (flow t).profit I := by
  calc
    _ ≤ ∑ i : Bool, if (G.route i).isSome then (-1:ℝ) else 0 := by
      unfold RoundFlow.profit
      apply Finset.sum_le_sum
      intro i _
      cases he : G.route i with
      | none => simp
      | some a =>
        obtain ⟨c,S⟩ := a
        have hc := (h.2.2.1 i c S he).1
        have hn : c ≠ 3 := by
          intro e; subst c; fin_cases t <;> simp [Z] at hc
        have hv : I.value i c = -1 := by simp [I, hn]
        cases S with
        | none => simp [hv]
        | some A =>
          have hnA : I.utility i A ≤ 0 := by
            apply Finset.sum_nonpos
            intro g _; simp [I]; split_ifs <;> norm_num
          simpa [hv] using hnA
    _ = -(count t : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, ← h.1]
      simp [RoundFlow.value]
    _ = _ := by
      fin_cases t <;> norm_num [RoundFlow.profit,Fintype.sum_bool,flow,chore,count,I,
        show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 3 by decide]

private def execution : Algorithm4Execution I input alloc where
  caseI := by decide
  T := 2
  T_eq := by decide
  rounds := fun t => ⟨chore t, goods t⟩
  flow := flow
  remainingChores := Z
  unattached := B
  q := count
  b := fun _ => 2
  q_first := by intro t; fin_cases t <;> decide
  q_later := by intro t; fin_cases t <;> decide
  chores_first := by intro t; fin_cases t <;> decide
  blocks_first := by intro t; fin_cases t <;> decide
  chores_next := by
    intro s t h
    have hs : s = 0 := Fin.ext (by omega)
    have ht : t = 1 := Fin.ext (by omega)
    subst s t
    ext c; fin_cases c <;> simp [Z,chore]
  blocks_next := by
    intro s t h
    have hs : s = 0 := Fin.ext (by omega)
    have ht : t = 1 := Fin.ext (by omega)
    subst s t
    ext S; simp [B,goods,eq_comm]
  counts := by intro t; fin_cases t <;> decide
  feasible := feasible
  decoded := by intro t i; fin_cases t <;> cases i <;> rfl
  maximumProfit := optimal
  output_owner := by
    intro g t i
    fin_cases t <;> cases i <;> fin_cases g <;> simp [alloc,chore,goods]

theorem solution : ¬ (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (input : BundleState Item) (A : Allocation Agent Item)
    (hinput : Algorithm2Output I input)
    (E : Algorithm4Execution I input A),
    (∀ g : Item, ∃! ti : Fin E.T × Agent, g ∈ E.object ti.1 ti.2) ∧ E.IsIMWPM) := by
  intro h
  obtain ⟨⟨t,i⟩,hmem,_⟩ := (h I input alloc initial execution).1 3
  change (3 : Fin 4) ∈ (chore t i).elim ∅ (fun c => insert c ((goods t i).getD ∅)) at hmem
  change Fin 2 at t
  fin_cases t <;> cases i <;> simp [chore,goods] at hmem
