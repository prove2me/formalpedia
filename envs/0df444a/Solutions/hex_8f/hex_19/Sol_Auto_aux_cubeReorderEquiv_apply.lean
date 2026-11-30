-- Prove2me | solution 1 for Auto.aux_cubeReorderEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:43.486654+00:00
-- url     : https://prove2.me/submissions/1a78c192-ace2-4471-9f0a-0e86f939d3f8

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
namespace Auto
theorem _root_.solution (d r : ℕ)
    (u : RealVector d) (y : RealVector d) (x : RealVector r) :
    aux_cubeReorderEquiv d r (u, (y, x)) = ((y, u), x) := rfl
end Auto
