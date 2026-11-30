-- Prove2me | solution 2 for Auto.aux_rv_ennreal_sq_sum_le_card_mul_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:16:12.442565+00:00
-- url     : https://prove2.me/submissions/c88f2cf4-c0de-4674-bde9-091e2cbdc5b3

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
theorem _root_.solution {ι : Type*} [Fintype ι]
    (a : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ∞) :
    (∑ i, a i) ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, a i ^ 2 := by
  have hsum : (∑ i, a i) ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ ↦ ha i
  have hsq : ∀ i, a i ^ 2 ≠ ∞ := fun i ↦ ENNReal.pow_ne_top (ha i)
  have hsumSq : (∑ i, a i ^ 2) ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ ↦ hsq i
  have hright : (Fintype.card ι : ℝ≥0∞) * ∑ i, a i ^ 2 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hsumSq
  apply (ENNReal.toReal_le_toReal (ENNReal.pow_ne_top hsum) hright).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun i _ ↦ hsq i)]
  simpa only [ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ ha i),
    ENNReal.toReal_pow, Finset.card_univ] using
    (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i ↦ (a i).toReal))
end Auto
