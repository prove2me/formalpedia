-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstLegCashTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:57.71599+00:00
-- url     : https://prove2.me/submissions/ecc17400-ae60-4a96-89f3-c914a8152cd6

import Theorems.hex_cd.hex_20.Thm_Mata2024_Bridges_switchFirstIndependentObservation
import Theorems.hex_ce.hex_9a.Thm_Mata2024_Bridges_independentStoppedCashTransfer
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (A B : ℝ≥0→Ω→ℝ)
    (g : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hg : Measurable g)
    (ha : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧
      ∀ t < S.hold 0 ω,A t ω = g (t,S.driver (0,i) ω))
    (hb : ∀ᵐ ω ∂S.Psingle i, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      ∀ t,B t ω = g (t,fun s => (S.single i).X s ω)) :
    stoppedNPV (S.Pmap i) (S.q i) A (S.hold 0) =
      ∫⁻ ω,discountedIntegral (S.q i+exitRate S i) (fun t => B t ω) ∂S.Psingle i := by
  let X (ω : Ω) (s : ℝ≥0) := (S.single i).X s ω
  letI : IsProbabilityMeasure (S.Pmap i) := (hS.2.2.1 i).2.1
  obtain ⟨hInd,hT⟩ := Mata2024.Bridges.switchFirstIndependentObservation S hS i
  have hmX : Measurable X := measurable_pi_lambda _ (fun t =>
    ((S.single i).adapted t).mono ((S.Fsingle i).le t) le_rfl)
  exact Mata2024.Bridges.independentStoppedCashTransfer (S.Pmap i) (S.Psingle i) (S.driver (0,i)) X (S.hold 0)
    (hS.2.2.2.2.1 0 i) hmX (hS.2.2.2.1 0).2 hInd
    (hS.2.2.2.2.2.2.2.2.2.1 i 0 i) (S.q i) (exitRate S i)
    (hS.2.2.1 i).2.2.1 (hS.2.2.1 i).2.2.2.1 hT A B g hg ha hb
