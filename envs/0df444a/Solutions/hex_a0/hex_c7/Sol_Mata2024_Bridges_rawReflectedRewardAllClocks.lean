-- Prove2me | solution 1 for Mata2024.Bridges.rawReflectedRewardAllClocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:18.600701+00:00
-- url     : https://prove2.me/submissions/71011fab-3332-4837-87ee-39ab2e87dfe1

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7a.hex_47.Thm_Mata2024_Bridges_rawWeakDrawdownClockFunctional
import Theorems.hex_45.hex_80.Thm_Mata2024_Bridges_rawDrawdownRewardFromClock
import Theorems.hex_9b.hex_28.Thm_Mata2024_Bridges_reflectedClockFromDrawdown
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α : ℝ) (hb : 0 < b) (f : ℝ→ℝ) (hf : Measurable f) (weak : Bool) :
    ∃ (G : (ℝ≥0→ℝ)→ℝ) (E : Set (ℝ≥0→ℝ)), Measurable G ∧ MeasurableSet E ∧
      (∀ᵐ ω ∂P, (fun t => M.X t ω) ∈ E) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 → p ∈ E →
        let Y (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup p t-p t)
        let T : ℝ≥0∞ := (if weak then weakBelow Y 0 () else strictBelow Y 0 () : WithTop ℝ≥0)
        G p = ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-α*t)*f (Y t.toNNReal ()) else 0 := by
  have H (T : (ℝ≥0→ℝ)→ℝ≥0∞) (E : Set (ℝ≥0→ℝ)) (hT : Measurable T) (hE : MeasurableSet E)
      (hX : ∀ᵐ ω ∂P, (fun t => M.X t ω) ∈ E)
      (hR : ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 → p∈E →
        let Y (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup p t-p t)
        T p=(if weak then weakBelow Y 0 () else strictBelow Y 0 () : WithTop ℝ≥0)) :
    ∃ (G : (ℝ≥0→ℝ)→ℝ) (E : Set (ℝ≥0→ℝ)), Measurable G ∧ MeasurableSet E ∧
      (∀ᵐ ω ∂P, (fun t => M.X t ω) ∈ E) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 → p ∈ E →
        let Y (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup p t-p t)
        let T : ℝ≥0∞ := (if weak then weakBelow Y 0 () else strictBelow Y 0 () : WithTop ℝ≥0)
        G p = ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-α*t)*f (Y t.toNNReal ()) else 0 := by
    obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.rawDrawdownRewardFromClock α b f hf T hT
    refine ⟨G,E,hmG,hE,hX,?_⟩
    intro p hp h0 hpE
    have K := hR p hp h0 hpE
    dsimp only at K ⊢
    exact (hG p hp h0).trans (by rw [K])
  cases weak
  · obtain ⟨T,hmT,hT⟩ := Noba2021.Bridges.measurableReflectedExitFunctional 0 b le_rfl
    refine H T univ hmT MeasurableSet.univ (Eventually.of_forall (fun _ => mem_univ _)) ?_
    intro p hp h0 hpE
    have H (s : ℝ≥0) : 0 ≤ LevyExtrema.SBA.runSup p s :=
      ((Noba2021.Bridges.runningSupForCadlag p hp h0).2.1 s).2
    have hZ : LevyExtrema.SBA.runSup p 0-p 0 < b := by
      unfold LevyExtrema.SBA.runSup
      simpa only [Icc_self,image_singleton,csSup_singleton,sub_self] using hb
    simp only [Bool.false_eq_true,if_false]
    rw [(Mata2024.Bridges.reflectedClockFromDrawdown b _ hZ).1]
    simpa only [max_eq_right (H _)] using hT p hp h0
  · obtain ⟨T,E,hmT,hmE,hX,hT⟩ := Mata2024.Bridges.rawWeakDrawdownClockFunctional M b hb
    refine H T E hmT hmE hX ?_
    intro p hp h0 hpE
    have hZ : LevyExtrema.SBA.runSup p 0-p 0 < b := by
      unfold LevyExtrema.SBA.runSup
      simpa only [Icc_self,image_singleton,csSup_singleton,sub_self] using hb
    simp only [if_true]
    rw [(Mata2024.Bridges.reflectedClockFromDrawdown b _ hZ).2]
    exact hT p hp h0 hpE
