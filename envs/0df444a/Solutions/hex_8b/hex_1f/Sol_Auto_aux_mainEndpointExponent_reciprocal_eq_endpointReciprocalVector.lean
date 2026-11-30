-- Prove2me | solution 1 for Auto.aux_mainEndpointExponent_reciprocal_eq_endpointReciprocalVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:13:29.142551+00:00
-- url     : https://prove2.me/submissions/f555a27c-22a0-47a1-bdbc-a0c42e0fae0c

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
public import Theorems.hex_8b.hex_88.Thm_Auto_aux_endpointWeight_formula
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
    {n : ℕ} (_hn : 2 ≤ n) (i : Fin n) :
    ((mainEndpointExponent n i)⁻¹).toReal = endpointReciprocalVector n i := by
  rw [mainEndpointExponent, endpointReciprocalVector, aux_endpointWeight_formula n i]
  let a : ℕ := i.val + min (n - i.val) 2
  have ha : a ≤ n + 1 := by
    dsimp [a]
    omega
  have hpow : (2 : ℝ) ^ a * (2 : ℝ) ^ (n + 1 - a) = (2 : ℝ) ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  change ((2 : ℝ≥0∞) ^ a)⁻¹.toReal = _
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow]
  push_cast
  rw [show (2 : ℝ) ^ (n + 1 - a) / (2 : ℝ) ^ (n + 1) =
      ((2 : ℝ) ^ a)⁻¹ by
    field_simp
    nlinarith [hpow]]
  rfl
end Auto
