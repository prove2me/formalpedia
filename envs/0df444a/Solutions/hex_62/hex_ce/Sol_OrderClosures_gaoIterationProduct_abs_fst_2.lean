-- Prove2me | solution 2 for OrderClosures.gaoIterationProduct_abs_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:36.710347+00:00
-- url     : https://prove2.me/submissions/1c7f01a5-4081-48b6-81b3-632ea773a77d

module
public import Definitions.hex_11.hex_dd.Def_LeanPool_OrderClosures_GaoLeungProblem_StageFormula
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Definitions.hex_78.hex_d3.Def_LeanPool_OrderClosures_GaoLeungProblem_Iterations
set_option autoImplicit true
@[expose] public section
public section
open OrderClosures
open Set
universe u v
theorem solution
    (κ : Cardinal.{u}) (x : GaoIterationProduct κ) (β : GaoComponentIndex κ) :
    |x|.1 β = |x.1 β| := by 
  rfl
