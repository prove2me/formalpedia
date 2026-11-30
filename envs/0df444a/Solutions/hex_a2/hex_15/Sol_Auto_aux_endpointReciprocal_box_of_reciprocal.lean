-- Prove2me | solution 1 for Auto.aux_endpointReciprocal_box_of_reciprocal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:19:37.188355+00:00
-- url     : https://prove2.me/submissions/c14a2938-dcb0-47a9-8453-2aa9e9c47b90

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
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {m : ℕ}
    (hreciprocal : ∀ i : Fin (m + 1),
      ((mainEndpointExponent (m + 1) i)⁻¹).toReal =
        endpointReciprocalVector (m + 1) i) :
    ∀ i : Fin (m + 1),
      0 < endpointReciprocalVector (m + 1) i ∧
        endpointReciprocalVector (m + 1) i ≤ 1 := by
  intro i
  rw [← hreciprocal i]
  let q : ℝ≥0∞ := mainEndpointExponent (m + 1) i
  have hq : 1 ≤ q := by
    unfold q mainEndpointExponent
    exact one_le_pow₀ (by norm_num)
  have hqtop : q ≠ ∞ := by
    unfold q mainEndpointExponent
    exact ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hqzero : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  constructor
  · exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hqtop)
      (ENNReal.inv_ne_top.mpr hqzero)
  · have hinvle : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq
    have hreal := (ENNReal.toReal_le_toReal
      (ENNReal.inv_ne_top.mpr hqzero) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).mpr hinvle
    simpa using hreal
end Auto
