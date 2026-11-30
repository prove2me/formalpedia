-- Prove2me | solution 1 for ProbabilityTheory.IsStable.exists_monotone_localSeq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:55:56.861394+00:00
-- url     : https://prove2.me/submissions/17329ad0-6ede-4531-9a7e-6412efb28ee1

import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_75.hex_ef.Thm_Continuous_stoppedProcess
import Theorems.hex_aa.hex_46.Thm_IsCadlag_stoppedProcess
import Theorems.hex_45.hex_ae.Thm_IsRightContinuous_stoppedProcess
import Theorems.hex_e8.hex_6d.Thm_MeasureTheory_IsStronglyPredictable_stoppedProcess
import Theorems.hex_25.hex_f6.Thm_MeasureTheory_stoppedProcess_indicator_stoppedProcess_indicator_of_le
import Theorems.hex_71.hex_81.Thm_ProbabilityTheory_IsPreLocalizingSequence_isLocalizingSequence_biInf_u0027__p2m_4474de6754d6
open MeasureTheory Filter Filtration
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}
theorem solution [Zero E] [FirstCountableTopology ι]
    [IsRightContinuous 𝓕] (hp : IsStable 𝓕 p) (hX : Locally p 𝓕 X P) :
    ∃ τ : ℕ → Ω → WithTop ι, IsLocalizingSequence 𝓕 τ P ∧ (∀ ω, Monotone (τ · ω)) ∧
      ∀ n, p (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n)) := by
  obtain ⟨τ, hτ, hpτ⟩ := hX
  have hτ' := (ProbabilityTheory.IsPreLocalizingSequence.isLocalizingSequence_biInf_u0027__p2m_4474de6754d6 hτ.toIsPreLocalizingSequence)
  refine ⟨_, hτ', fun ω n m hnm ↦ biInf_mono fun k hk ↦ hnm.trans hk, fun n ↦ ?_⟩
  have h_le : (fun ω ↦ ⨅ j ≥ n, τ j ω) ≤ τ n := fun _ ↦ (iInf_le _ n).trans <| iInf_le _ le_rfl
  rw [← stoppedProcess_indicator_stoppedProcess_indicator_of_le h_le]
  exact hp _ (hpτ n) _ (hτ'.isStoppingTime n)
