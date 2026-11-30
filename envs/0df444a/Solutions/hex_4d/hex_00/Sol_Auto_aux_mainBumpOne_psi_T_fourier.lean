-- Prove2me | solution 1 for Auto.aux_mainBumpOne_psi_T_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:52.113364+00:00
-- url     : https://prove2.me/submissions/61c15007-15ac-4233-b424-e9fe6c836390

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_59.hex_45.Thm_Auto_aux_mainAuxOne_fourier_real_const_mul
public import Theorems.hex_5f.hex_41.Thm_Auto_aux_mainBumpOne_T_const_mul
public import Theorems.hex_88.hex_d9.Thm_Auto_aux_mainBumpOne_psi_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦
      (Auto.aux_sd_T
        (fun y ↦ aux_mainBumpOne_psi phi y) x : ℂ)) xi =
      (((3 * C_uniPair)⁻¹ : ℝ) : ℂ) *
        FourierTransform.fourier (fun x : ℝ ↦
          (Auto.aux_sd_T (fun y ↦ phi y) x : ℂ)) xi := by
  have hsmooth : ContDiff ℝ 1 (fun x : ℝ => phi x) := phi.smooth 1
  have hT := aux_mainBumpOne_T_const_mul (3 * C_uniPair)⁻¹ (fun x : ℝ => phi x)
    hsmooth
  rw [show (fun y : ℝ => aux_mainBumpOne_psi phi y) =
      fun y => (3 * C_uniPair)⁻¹ * phi y by
        funext y
        exact aux_mainBumpOne_psi_apply phi y,
    hT, aux_mainAuxOne_fourier_real_const_mul]
end Auto
