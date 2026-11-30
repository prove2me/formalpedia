-- Prove2me | solution 1 for Auto.aux_integral_gaussianRescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:33:44.985872+00:00
-- url     : https://prove2.me/submissions/e533b720-6f67-4069-9073-b7ed8b06af22

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_f5.hex_c7.Thm_Auto_aux_integral_gaussian


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, gaussianRescale t x) = 1 := by
  change (∫ x : ℝ, t⁻¹ * Auto.gaussian (t⁻¹ * x)) = 1
  rw [integral_const_mul,
    Measure.integral_comp_inv_mul_left Auto.gaussian t,
    aux_integral_gaussian]
  simp [smul_eq_mul, abs_of_pos ht, ht.ne']
end Auto
