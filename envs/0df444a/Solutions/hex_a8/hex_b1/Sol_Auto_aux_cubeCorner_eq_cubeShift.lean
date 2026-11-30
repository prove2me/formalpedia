-- Prove2me | solution 1 for Auto.aux_cubeCorner_eq_cubeShift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:29.4622+00:00
-- url     : https://prove2.me/submissions/5901e70c-7ff6-4e3e-b6e4-2a0cc2c90335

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
theorem _root_.solution (k : ℕ) (h : Fin k → Fin 2)
    (a u : RealVector k) :
    cubeCorner (a, a + u) h = cubeShift k k le_rfl h u a := by
  funext j
  simp [cubeCorner, cubeShift, cubeShiftVector]
  split_ifs <;> ring
end Auto
