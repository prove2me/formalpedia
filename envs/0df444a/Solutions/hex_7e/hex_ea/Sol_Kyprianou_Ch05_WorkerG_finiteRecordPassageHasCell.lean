-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.finiteRecordPassageHasCell
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:24.110723+00:00
-- url     : https://prove2.me/submissions/b6007841-5055-4186-9efe-2a602a64128e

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
    (S : ℕ → ℝ) (N : ℕ) (x : ℝ) (hx : 0 < x)
    (hS0 : S 0 = 0) (hMax : ∀ t, Y t w ≤ S N)
    (hfin : PassageFinite Y (fun _ => ⊤) x w) :
    ∃ n : ℕ, n < N ∧ S n ≤ x ∧ x < S (n+1) := by
  have hN : x < S N := by
    by_contra! hn
    apply hfin
    unfold strictUpcrossing
    have hEmpty : {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < Y t w} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => not_lt_of_ge ((hMax t).trans hn) h.2.2
    rw [hEmpty, Set.image_empty, sInf_empty]
  classical
  have hex : ∃ k : ℕ, x < S k := ⟨N, hN⟩
  let k := Nat.find hex
  have hk : x < S k := Nat.find_spec hex
  have hkN : k ≤ N := Nat.find_min' hex hN
  have hk0 : 0 < k := by
    by_contra! hh
    have he : k = 0 := Nat.eq_zero_of_le_zero hh
    rw [he, hS0] at hk
    linarith
  refine ⟨k-1, by omega, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (by omega : k-1 < k))
  · rwa [show k-1+1 = k by omega]
