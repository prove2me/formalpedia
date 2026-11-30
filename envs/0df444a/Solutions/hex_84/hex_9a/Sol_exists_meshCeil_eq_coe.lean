-- Prove2me | solution 1 for exists_meshCeil_eq_coe
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:20:50.726025+00:00
-- url     : https://prove2.me/submissions/5a68e6d9-1e74-42e7-a18b-d1ecced1c697

import Theorems.hex_c8.hex_98.Thm_meshCeil_ne_top
import Theorems.hex_77.hex_d7.Thm_mesh_mem_of_meshCeil_eq_coe
import Definitions.hex_54.hex_d3.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F016

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

section Estimate

section equation5

end equation5

end Estimate

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.
section WeightsSumConv

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}

variable [IsFiniteMeasure P]

end WeightsSumConv

-- We define the martingale part in the Doob-Meyer decomposition: the càdlàg modification of the
-- martingale of conditional expectations of the `L¹` limit `martingaleLim`.
section MartingalePartLimDef

section

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}

end

end MartingalePartLimDef

-- We define the predictable part in the Doob-Meyer decomposition: the process minus the càdlàg
-- martingale part.
section PredictablePartLimDef

end PredictablePartLimDef

-- We discretize a stopping time from the right along the meshes.


variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

theorem solution (n : ℕ) {ω : Ω} (hτ : τ ω ≠ ⊤) :
    ∃ u ∈ mesh ι n, meshCeil n τ ω = (u : WithTop ι) ∧ τ ω ≤ (u : WithTop ι) := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (meshCeil_ne_top n hτ)
  obtain ⟨h1, h2⟩ := mesh_mem_of_meshCeil_eq_coe hu.symm
  exact ⟨u, h1, hu.symm, h2⟩
