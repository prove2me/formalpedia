-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonTContinuation.analyticOnNhd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:59:24.819459+00:00
-- url     : https://prove2.me/submissions/15526932-84a2-47f8-a5c8-4064501c30c1

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsRegCarlsonTContinuation
theorem _root_.solution {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonTContinuation z G) : AnalyticOnNhd ℂ G Set.univ :=
  hG.1
end IsRegCarlsonTContinuation
end DirichletTransform
