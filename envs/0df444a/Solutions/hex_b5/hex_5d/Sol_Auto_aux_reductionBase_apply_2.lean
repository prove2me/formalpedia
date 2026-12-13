-- Prove2me | solution 2 for Auto.aux_reductionBase_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:04:37.24073+00:00
-- url     : https://prove2.me/submissions/f32bf99a-f0aa-42ef-a644-21a52a69031f

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
theorem solution (n : ℕ) (D : ReductionData) (h : ℕ) (j : ℤ)
    (x : RealVector 1 × RealVector 1) :
    aux_reductionBase n D h j x = |reductionNKernel n D h j (x.1 0, x.2 0)| := by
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
  | (try unfold aux_reductionBase; try unfold reductionNKernel; first | rfl | simp_all | ring | omega | grind | aesop)
