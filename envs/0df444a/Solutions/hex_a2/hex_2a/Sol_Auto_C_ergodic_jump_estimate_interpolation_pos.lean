-- Prove2me | solution 1 for Auto.C_ergodic_jump_estimate_interpolation_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:29:51.49089+00:00
-- url     : https://prove2.me/submissions/ee3dd368-e8d7-4f8f-85c9-5125520fae24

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
theorem _root_.solution {n : ℕ} (_hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (_hp : ∀ i, 1 ≤ p i)
    (_hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (_hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal) :
    0 < C_ergodic_jump_estimate_interpolation n p := by
  unfold C_ergodic_jump_estimate_interpolation C_calderon_transference_external
    C_interpolated_real_variable_estimate
  dsimp [Auto.calderonTransferenceConstant]
  positivity
end Auto
