-- Prove2me | solution 1 for BrownOzawa268.folner_to_net
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:31.433069+00:00
-- url     : https://prove2.me/submissions/64afaa53-8de9-478c-a79f-58becc907d83

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Definitions.hex_8e.hex_68.Def_BrownOzawa_BrownOzawa268
import Theorems.hex_e3.hex_68.Thm_BrownOzawa268_approximate

open BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]
theorem solution (h : Folner G) :
    ∃ u : (Finset G × ℕ) → G → ℂ,
      (∀ i, u i 1 = 1 ∧ (Function.support (u i)).Finite ∧ PositiveDefinite (u i)) ∧
      ∀ g, Tendsto (fun i => u i g) atTop (𝓝 1) := by
  choose u hu hs hp hd using fun i : Finset G × ℕ =>
    approximate h i.1 (show (0 : ℝ) < 1 / (i.2 + 1 : ℝ) by positivity)
  refine ⟨u, fun i => ⟨hu i, hs i, hp i⟩, fun g => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  refine eventually_atTop.2 ⟨({g}, k), fun i hi => ?_⟩
  have sub : ({g} : Finset G) ⊆ i.1 := hi.1
  exact (hd i g (sub (mem_singleton_self _))).trans (hk i.2 hi.2)
