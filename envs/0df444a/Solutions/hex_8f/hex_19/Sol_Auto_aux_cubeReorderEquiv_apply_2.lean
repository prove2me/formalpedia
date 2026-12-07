-- Prove2me | solution 2 for Auto.aux_cubeReorderEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:45.040706+00:00
-- url     : https://prove2.me/submissions/4c284f0d-9cea-4a50-8eb3-6151dd5c943c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
theorem solution (d r : ℕ)
    (u : RealVector d) (y : RealVector d) (x : RealVector r) :
    aux_cubeReorderEquiv d r (u, (y, x)) = ((y, u), x) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
