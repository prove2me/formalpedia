-- Prove2me | solution 1 for Auto.aux_interpolatedExponent_reciprocal_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:14:35.970631+00:00
-- url     : https://prove2.me/submissions/072b7b56-7817-4fa5-af95-abcb12e56f3f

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
public import Theorems.hex_bd.hex_48.Thm_Auto_exponent_polytope_of_exponents
public import Theorems.hex_71.hex_06.Thm_Auto_aux_interpolatedExponent_ne_top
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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hpoly : (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope n) :
    ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have hptop : ∀ i, p i ≠ ∞ :=
    aux_interpolatedExponent_ne_top hn p hp hpoly
  have hreal : (∑ i, ((p i)⁻¹).toReal) = 1 / 2 :=
    (exponent_polytope_of_exponents hn p hp).mp hpoly |>.1
  have hsum_top : (∑ i, (p i)⁻¹) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i _
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (hp i)))
  apply (ENNReal.toReal_eq_toReal_iff' hsum_top (by norm_num)).mp
  rw [ENNReal.toReal_sum]
  · simpa using hreal
  · intro i _
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (hp i)))
end Auto
