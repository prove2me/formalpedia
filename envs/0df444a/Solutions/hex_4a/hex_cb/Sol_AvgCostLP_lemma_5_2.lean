-- Prove2me | solution 1 for AvgCostLP.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:54:01.671423+00:00
-- url     : https://prove2.me/submissions/db57698a-d4de-4e96-8615-75a3d7dc6e93

import Mathlib
import Definitions.hex_50.hex_d5.Def_AvgCostLP_IsPrimalFeasible
import Definitions.hex_6c.hex_03.Def_AvgCostLP_IsDualFeasible

open MeasureTheory ProbabilityTheory Filter Topology AvgCostLP
open scoped ENNReal BoundedContinuousFunction

theorem solution {X A : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Countable A]
    (M : Model X A)
    {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (γ : I → Measure (X × A)) (ρ : ℝ)
    (h53 : ∀ h : X → ℝ, IsBoundedBorel h → Tendsto (fun i => residual M (γ i) h) atTop (𝓝 0))
    (h54 : Tendsto (fun i => (∫⁻ p, M.c p ∂(γ i)).toReal) atTop (𝓝 ρ))
    (H : Set (X → ℝ)) (hH : H.Countable) (hHb : ∀ h ∈ H, IsBoundedBorel h) :
    ∃ i : ℕ → I, (∀ h ∈ H, Tendsto (fun n => residual M (γ (i n)) h) atTop (𝓝 0)) ∧
      Tendsto (fun n => (∫⁻ p, M.c p ∂(γ (i n))).toReal) atTop (𝓝 ρ) := by
  haveI : Countable H := hH.to_subtype
  let R : I → H → ℝ := fun i h => residual M (γ i) h.val
  have hR : Tendsto R atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun h => h53 h.val (hHb h.val h.property)
  let F : I → ℝ × (H → ℝ) := fun i => ((∫⁻ p, M.c p ∂(γ i)).toReal, R i)
  have hF : Tendsto F atTop (𝓝 (ρ, 0)) := h54.prodMk_nhds hR
  -- Only the pulled-back neighborhood filter needs a countable basis.
  haveI : NeBot (comap F (𝓝 (ρ, 0))) := neBot_of_le (tendsto_iff_comap.mp hF)
  obtain ⟨i, hi⟩ := Filter.exists_seq_tendsto (comap F (𝓝 (ρ, 0)))
  have hseq := tendsto_comap_iff.mp hi
  exact ⟨i, fun h hh => tendsto_pi_nhds.mp hseq.snd_nhds ⟨h, hh⟩, hseq.fst_nhds⟩
