-- Prove2me | solution 3 for Auto.aux_cubeReorderEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:01.324068+00:00
-- url     : https://prove2.me/submissions/c1ca7f34-0412-4223-9d4e-42d9a0f09cc0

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold aux_cubeReorderEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
