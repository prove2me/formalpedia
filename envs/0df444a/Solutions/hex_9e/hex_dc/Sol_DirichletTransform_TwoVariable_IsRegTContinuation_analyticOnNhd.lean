-- Prove2me | solution 1 for DirichletTransform.TwoVariable.IsRegTContinuation.analyticOnNhd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:05:07.191637+00:00
-- url     : https://prove2.me/submissions/de397fd3-f4f1-4237-a552-b2c18c1e9f46

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
namespace IsRegTContinuation
theorem _root_.solution {x y : ℂ} {G : (Fin 2 → ℂ) → ℂ}
    (hG : IsRegTContinuation x y G) : AnalyticOnNhd ℂ G Set.univ :=
  hG.1
end IsRegTContinuation
end DirichletTransform.TwoVariable
