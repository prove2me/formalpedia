-- Prove2me | solution 1 for Auto.doublyCauchySchwarzKernel_diagonalBand_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:06:29.416215+00:00
-- url     : https://prove2.me/submissions/638e4163-0731-456f-ab12-57086b77188d

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_1d.hex_70.Thm_Auto_diagonalBand_factorization_endpoint

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (D : ReductionData) (h : ℕ) (J : ℕ) :
    (fun y => ∑ j ∈ Finset.range J, aux_diagonalBandSequence D h (j : ℤ) y) =
      doublyCauchySchwarzKernel
        (fun l : Fin J => aux_liftPlaneKernel (reductionNKernel 2 D h (l.1 : ℤ)))
        (fun l : Fin J => reductionSigma D h (l.1 : ℤ)) (0 : Fin 1) := by
  funext y
  unfold doublyCauchySchwarzKernel
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show aux_diagonalBandSequence D h (l : ℤ) =
      aux_liftPlaneKernel (aux_diagonalBandKernel D.kernel D.a h (l : ℤ)) by rfl]
  rw [diagonalBand_factorization_endpoint D h (l : ℤ)]
  simp [diagonalConvolution, aux_liftPlaneKernel, aux_diagonalShift,
    Finset.mem_range.mp hl]
end Auto
