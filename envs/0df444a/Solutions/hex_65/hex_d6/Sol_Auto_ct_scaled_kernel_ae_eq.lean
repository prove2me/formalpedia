-- Prove2me | solution 1 for Auto.ct_scaled_kernel_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:22:12.047003+00:00
-- url     : https://prove2.me/submissions/705d4f6e-a9e1-423a-b22d-b2dcdc2a9108

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_a1.hex_92.Thm_Auto_ct_kernel_eq_of_ne_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (t : ℝ) (ht : 0 < t) :
    (fun s : ℝ ↦ Auto.ctUnitIntervalKernel (t⁻¹ * s)) =ᵐ[volume]
      fun s ↦ unitIntervalKernel (t⁻¹ * s) := by
  filter_upwards [volume.ae_ne t] with s hs
  apply ct_kernel_eq_of_ne_one
  intro h
  apply hs
  calc
    s = (t * t⁻¹) * s := by rw [mul_inv_cancel₀ ht.ne', one_mul]
    _ = t * (t⁻¹ * s) := by ring
    _ = t := by rw [h, mul_one]
end Auto
