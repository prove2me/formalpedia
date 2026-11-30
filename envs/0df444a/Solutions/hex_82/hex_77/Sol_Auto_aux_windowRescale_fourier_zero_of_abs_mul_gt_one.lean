-- Prove2me | solution 1 for Auto.aux_windowRescale_fourier_zero_of_abs_mul_gt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:10:15.599297+00:00
-- url     : https://prove2.me/submissions/fc1bc81f-511c-4eb2-a39c-a42e4b75395a

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_e2.hex_35.Thm_Auto_aux_windowRescale_fourier

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow C_uniPair N_uniPair phi)
    {t : ℝ} (ht : 0 < t) (xi : ℝ) (hxi : 1 < |t * xi|) :
    FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi = 0 := by
  rw [aux_windowRescale_fourier t ht phi xi]
  by_contra hzero
  have hmem : t * xi ∈ Function.support
      (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) :=
    Function.mem_support.mpr hzero
  have hbound : t * xi ∈ Set.Icc (-1 : ℝ) 1 := hwin.2.2.1 hmem
  exact (not_lt_of_ge (abs_le.mpr hbound)) hxi
end Auto
