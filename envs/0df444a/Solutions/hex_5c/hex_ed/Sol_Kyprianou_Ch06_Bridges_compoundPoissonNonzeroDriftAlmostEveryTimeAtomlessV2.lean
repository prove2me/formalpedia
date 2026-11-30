-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.compoundPoissonNonzeroDriftAlmostEveryTimeAtomlessV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:20:35.61081+00:00
-- url     : https://prove2.me/submissions/e66d67db-067f-4184-bb15-8f7ed394d18e

import Theorems.hex_e9.hex_49.Thm_Kyprianou_Ch05_killedPotential_shiftedChunk_compoundPoisson_atom_classification
import Theorems.hex_a1.hex_f5.Thm_Kyprianou_Ch06_Bridges_nonzeroDriftCountableExceptionalLevelsV2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Compound Poisson motion with nonzero drift has no given atom at almost every positive time. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (tau Y : Nat → Omega → Real) (r : NNReal)
    (F : Measure Real) [IsProbabilityMeasure F]
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F P)
    (d x : Real) (hd0 : d ≠ 0) :
    ∀ᵐ t ∂(volume : Measure Real), 0 < t →
      P {w | LevyFoundations.compoundPoisson d tau Y t w = x} = 0 := by
  let A : Set Real := {y | F {y} ≠ 0}
  have hA : A.Countable := by
    have h : {y : Real | 0 < F {y}}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion
        (μ := F) (As := fun y : Real => ({y} : Set Real))
        (fun _ => measurableSet_singleton _) (fun _ _ h => Set.disjoint_singleton.mpr h)
    simpa [A, pos_iff_ne_zero] using h
  letI : Countable A := hA.to_subtype
  let B : Set Real := Set.range (fun l : List A => (l.map Subtype.val).sum)
  have hB : B.Countable := Set.countable_range _
  have hlift (l : List Real) (h : ∀ y ∈ l, F {y} ≠ 0) :
      ∃ l' : List A, l'.map Subtype.val = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons y l ih =>
      obtain ⟨l',hl'⟩ := ih (fun z hz => h z (List.mem_cons_of_mem y hz))
      exact ⟨⟨y,h y (by simp)⟩ :: l', by simp [hl']⟩
  have hae := Kyprianou.Ch06.Bridges.nonzeroDriftCountableExceptionalLevelsV2
    (fun _ => B) (fun _ => hB) d x hd0
  filter_upwards [hae] with t ht hpos
  by_contra hne
  have hcast : (t.toNNReal : Real) = t := Real.coe_toNNReal _ hpos.le
  have hne' : P {w | LevyFoundations.compoundPoisson d tau Y
      (t.toNNReal : Real) w = x} ≠ 0 := by rwa [hcast]
  obtain ⟨l,hl,hx⟩ :=
    Kyprianou.Ch05.killedPotential_shiftedChunk_compoundPoisson_atom_classification
      P tau Y r F hd d t.toNNReal x hne'
  rw [hcast] at hx
  obtain ⟨l',hl'⟩ := hlift l hl
  apply ht 0
  refine ⟨l',?_⟩
  change (l'.map Subtype.val).sum = x - d * t
  rw [hl']
  linarith
