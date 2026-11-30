-- Prove2me | solution 1 for Auto.aux_planeFourier_nonWhitneyCorrection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:09:17.469168+00:00
-- url     : https://prove2.me/submissions/f5e371f7-a6ec-4c5d-aa9a-865380bbb5d4

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_14.hex_5c.Thm_Auto_aux_planeFourier_sub_of_memW0
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (f g h : ℝ → ℝ) (hf : MemW0 f) (hg : MemW0 g) (hh : MemW0 h)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (fun v => tensorSquare f v -
      (tensorSquare h v - tensorSquare g v)) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 0) *
          FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 1) +
        FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (xi 0) *
          FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (xi 1) -
        FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) (xi 0) *
          FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) (xi 1) := by
  have hfT : MemW0 (tensorSquare f) := aux_memW0_tensorSquare f hf
  have hgT : MemW0 (tensorSquare g) := aux_memW0_tensorSquare g hg
  have hhT : MemW0 (tensorSquare h) := aux_memW0_tensorSquare h hh
  rw [aux_planeFourier_sub_of_memW0 _ _ hfT (aux_memW0_sub hhT hgT) xi,
    aux_planeFourier_sub_of_memW0 _ _ hhT hgT xi,
    aux_planeFourier_tensorSquare, aux_planeFourier_tensorSquare,
    aux_planeFourier_tensorSquare]
  ring
end Auto
