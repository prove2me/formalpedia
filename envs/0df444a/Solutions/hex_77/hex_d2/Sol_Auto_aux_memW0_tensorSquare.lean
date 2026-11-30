-- Prove2me | solution 1 for Auto.aux_memW0_tensorSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:56:55.77585+00:00
-- url     : https://prove2.me/submissions/68dd29a6-ded3-4aa9-acaf-bf21ac978105

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (tensorSquare phi) := by
  change MemW0 (fun y : ℝ × ℝ => phi y.1 * phi y.2)
  exact hphi.aux_mul_prod hphi
end Auto
