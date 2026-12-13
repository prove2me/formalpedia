-- Prove2me | solution 2 for Auto.aux_continuous_coordinateSum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.558666+00:00
-- url     : https://prove2.me/submissions/a3f90d2d-0345-4027-b218-8a8381c67d0f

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
theorem solution (d : ℕ) : Continuous (@coordinateSum d) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold coordinateSum; first | fun_prop | continuity | measurability | simp_all | aesop)
