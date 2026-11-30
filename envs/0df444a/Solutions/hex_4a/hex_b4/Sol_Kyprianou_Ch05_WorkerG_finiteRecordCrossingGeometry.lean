-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.finiteRecordCrossingGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:25.460945+00:00
-- url     : https://prove2.me/submissions/af5a29e1-ef18-4095-843e-668a4c75436e

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch05

theorem solution
    {Ω : Type} (Y : NNReal → Ω → ℝ) (w : Ω)
    (T : ℕ → NNReal) (S : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (hT : T n < T (n+1)) (hS : ∀ k, Y (T k) w = S k)
    (hBefore : ∀ t, t < T (n+1) → Y t w ≤ S n)
    (hBelow : S n ≤ x) (hAbove : x < S (n+1)) :
    PassageFinite Y (fun _ => ⊤) x w ∧
    passageFiniteTime Y (fun _ => ⊤) x w = T (n+1) ∧
    passageOvershoot Y (fun _ => ⊤) x w = S (n+1)-x ∧
    runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w = S n := by
  have ht : 0 < T (n+1) := (show 0 ≤ T n from zero_le).trans_lt hT
  have hcross : strictUpcrossing Y (fun _ => ⊤) x w = (T (n+1) : WithTop NNReal) := by
    unfold strictUpcrossing
    apply le_antisymm
    · exact sInf_le ⟨T (n+1), ⟨ht, WithTop.coe_lt_top _, by rwa [hS]⟩, rfl⟩
    · apply le_sInf
      rintro _ ⟨t, ⟨_, _, hval⟩, rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt fun h => not_lt_of_ge
        ((hBefore t h).trans hBelow) hval)
  have hfin : PassageFinite Y (fun _ => ⊤) x w := by
    unfold PassageFinite
    rw [hcross]
    exact WithTop.coe_ne_top
  have htime : passageFiniteTime Y (fun _ => ⊤) x w = T (n+1) := by
    rw [passageFiniteTime, hcross]
    rfl
  have hsup : runningSupremumBefore Y (T (n+1)) w = S n := by
    unfold runningSupremumBefore
    let V : Set ℝ := {z | ∃ s : NNReal, s < T (n+1) ∧ z = Y s w}
    have hmem : S n ∈ V := ⟨T n, hT, (hS n).symm⟩
    have hb : BddAbove V := ⟨S n, by
      rintro _ ⟨s, hs, rfl⟩
      exact hBefore s hs⟩
    exact le_antisymm (csSup_le ⟨S n, hmem⟩ (by
      rintro _ ⟨s, hs, rfl⟩
      exact hBefore s hs)) (le_csSup hb hmem)
  refine ⟨hfin, htime, ?_, ?_⟩
  · rw [passageOvershoot, htime, hS]
  · rw [htime, hsup]
