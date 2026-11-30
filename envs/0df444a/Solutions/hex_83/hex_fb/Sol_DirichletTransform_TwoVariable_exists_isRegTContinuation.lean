-- Prove2me | solution 1 for DirichletTransform.TwoVariable.exists_isRegTContinuation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:53.499165+00:00
-- url     : https://prove2.me/submissions/bc92d038-7525-4694-aa2a-672b968b23ba

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
public import Theorems.hex_f7.hex_20.Thm_DirichletTransform_exists_isRegCarlsonTContinuation


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution {x y : ℂ} (hxy : TVariableDomain x y) :
    ∃ G : (Fin 2 → ℂ) → ℂ, IsRegTContinuation x y G :=
  exists_isRegCarlsonTContinuation hxy
end DirichletTransform.TwoVariable
