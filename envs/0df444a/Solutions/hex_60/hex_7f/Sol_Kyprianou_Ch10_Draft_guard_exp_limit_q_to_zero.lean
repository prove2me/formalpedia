-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_exp_limit_q_to_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:53:03.169556+00:00
-- url     : https://prove2.me/submissions/56383f5d-b9eb-4ca3-92ed-e2a1b32e8307

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter
open scoped Topology
theorem solution :
    ∀ (x : ℝ), 0 ≤ x →
      Tendsto (fun q : ℝ => Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform q x)
        (𝓝 0) (𝓝 1) := by
  intro x hx
  unfold Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform
  unfold Kyprianou.Ch10.Wormhole.R5.killingLaplaceExponent
  have hneg : Continuous (fun q : ℝ => -(q * x)) :=
    (continuous_id.mul continuous_const).neg
  have hcomp : Continuous (fun q : ℝ => Real.exp (-(q * x))) :=
    Real.continuous_exp.comp hneg
  refine hcomp.tendsto' 0 1 ?_
  simp
