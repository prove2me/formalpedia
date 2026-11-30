-- Prove2me | solution 1 for Auto.fourierReal_standardBumpRescale_sub_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:01:29.431145+00:00
-- url     : https://prove2.me/submissions/b7113e1f-648b-4615-93f1-9e74c47e4586

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_b4.hex_7a.Thm_Auto_standardBumpFourier_integrable
public import Theorems.hex_5b.hex_31.Thm_Auto_aux_fourierReal_standardBumpRescale_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun u => aux_fourierReal
      (fun x => standardBumpRescale s x - standardBumpRescale t x) u) := by
  let phiHat : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
  have hphi : Integrable phiHat := by
    exact standardBumpFourier_integrable
  have hsint : Integrable (fun u => phiHat (s * u)) :=
    hphi.comp_mul_left' (ne_of_gt hs)
  have htint : Integrable (fun u => phiHat (t * u)) :=
    hphi.comp_mul_left' (ne_of_gt ht)
  apply (hsint.sub htint).congr
  filter_upwards [] with u
  simpa [phiHat] using
    (aux_fourierReal_standardBumpRescale_sub s t u hs ht).symm
end Auto
