-- Prove2me | solution 1 for FinalStateConjecture.final_state_conjecture
-- status  : ACCEPTED   (disprove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:46:09.697166+00:00
-- url     : https://prove2.me/submissions/913eb666-a40b-415b-b572-e9e801c462df

import Mathlib
import Definitions.hex_ab.hex_ff.Def_FinalState_Defs

open Filter
open FinalStateConjecture

/-- A non-separating Kerr black hole on a constant trajectory. -/
noncomputable def holeOne : KerrBlackHole where
  mass := 1
  spin := 0
  trajectory := fun _ => 0
  mass_pos := by norm_num
  spin_bound := by simp

/-- A distinct black hole on the same constant trajectory. -/
noncomputable def holeTwo : KerrBlackHole where
  mass := 2
  spin := 0
  trajectory := fun _ => 0
  mass_pos := by norm_num
  spin_bound := by simp

/-- Two different holes that do not move apart. -/
noncomputable def badState : FinalState := by
  classical
  exact {
    blackHoles := {holeOne, holeTwo}
    radiation := fun _ => 0
  }

/-- A setup satisfying every GRSetup field but evolving only to `badState`. -/
noncomputable def badSetup : GRSetup where
  Data := Unit
  isGeneric := fun _ => True
  isAsymptoticallyFlat := fun _ => True
  isVacuum := fun _ => True
  evolvesTo := fun _ state => state = badState
  hasGenericData := ⟨(), trivial, trivial, trivial⟩
  evolution_exists := by
    intro data hdata
    exact ⟨badState, rfl⟩

lemma holes_distinct : holeOne ≠ holeTwo := by
  intro h
  have hm := congrArg KerrBlackHole.mass h
  norm_num [holeOne, holeTwo] at hm

lemma badState_not_final : ¬ IsFinalState badState := by
  unfold IsFinalState
  intro h
  have hm : MovingApart holeOne holeTwo := h
    (by simp [badState]) (by simp [badState]) holes_distinct
  unfold MovingApart holeOne holeTwo at hm
  simp only at hm
  have hev : ∀ᶠ _t : ℝ in atTop, (1 : ℝ) ≤ 0 := by
    simpa using hm.eventually_ge_atTop (1 : ℝ)
  obtain ⟨t, ht⟩ := hev.exists
  norm_num at ht

theorem solution : ¬ (∀ S : GRSetup,
    ∀ data : S.Data, S.isGeneric data ∧ S.isAsymptoticallyFlat data ∧ S.isVacuum data →
      ∃ state : FinalState, S.evolvesTo data state ∧ IsFinalState state) := by
  intro hfinal
  obtain ⟨state, hevolves, hgood⟩ := hfinal badSetup () ⟨trivial, trivial, trivial⟩
  change state = badState at hevolves
  subst state
  exact badState_not_final hgood

#print axioms solution
