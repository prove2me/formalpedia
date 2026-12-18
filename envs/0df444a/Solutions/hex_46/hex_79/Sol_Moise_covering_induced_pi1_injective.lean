-- Prove2me | solution 1 for Moise.covering_induced_pi1_injective
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T11:40:59.69167+00:00
-- url     : https://prove2.me/submissions/030cc6d5-19c5-4e55-9328-3f3a12fe4cb0

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false

theorem solution {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (g : E → B) (hg : IsCoveringMap g) (e₀ : E) :
    Function.Injective (FundamentalGroup.map ⟨g, hg.continuous⟩ e₀) :=
  hg.injective_path_homotopic_map e₀ e₀
