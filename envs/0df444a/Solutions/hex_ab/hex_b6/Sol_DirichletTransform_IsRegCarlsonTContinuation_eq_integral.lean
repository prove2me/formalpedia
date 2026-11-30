-- Prove2me | solution 1 for DirichletTransform.IsRegCarlsonTContinuation.eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:57:16.532885+00:00
-- url     : https://prove2.me/submissions/4ac06343-10e2-463b-8b4f-199ddf389801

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
    (hG : IsRegCarlsonTContinuation z G) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) : G b = regCarlsonTIntegral b z :=
  hG.2 hb
end IsRegCarlsonTContinuation
end DirichletTransform
