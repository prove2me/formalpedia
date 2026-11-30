-- Prove2me | solution 1 for Auto.aux_mToKDiagonalRawEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:08:15.521424+00:00
-- url     : https://prove2.me/submissions/9dc40107-bc05-4a3f-8772-b48ed2dfd343

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_98.hex_28.Thm_Auto_aux_sub_smul_diagonalDirection

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (i : Fin k)
    (z : RealVector k × ℝ) (p : RealVector (k - 1)) (q : ℝ) :
    aux_mToKDiagonalRawEquiv k hk i (z, (p, q)) =
      (aux_diagonalShift (mToKPoint k hk z p) i q, q) := by
  simp [aux_mToKDiagonalRawEquiv, aux_mToKDiagonalRawAssoc, aux_convolutionAlongShear,
    aux_mToKContinuousLinearEquiv, aux_mToKLinearEquiv,
    aux_sub_smul_diagonalDirection]
end Auto
