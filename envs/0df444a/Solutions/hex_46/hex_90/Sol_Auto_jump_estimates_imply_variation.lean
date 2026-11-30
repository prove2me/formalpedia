-- Prove2me | solution 1 for Auto.jump_estimates_imply_variation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:08:46.491266+00:00
-- url     : https://prove2.me/submissions/edf7fbda-f1ac-49ee-a9c5-4add7cd40960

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
public import Theorems.hex_0d.hex_6c.Thm_Auto_naturalVariationSeminorm_le_jump_bound
public import Theorems.hex_87.hex_99.Thm_Auto_ennreal_root_constant_eq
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
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) {r0 D r : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D) (hr : r0 < r)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0)) :
    naturalVariationSeminorm a r ≤ ENNReal.ofReal
      (2 ^ (1 - 1 / r0) * (r / (r - r0)) ^ (1 / r) * √D) := by
  have hr0pos : 0 < r0 := by linarith
  have hrpos : 0 < r := lt_trans hr0pos hr
  have hq : 0 ≤ r / (r - r0) := by
    apply div_nonneg
    · exact hrpos.le
    · linarith
  have hC : 0 ≤ 2 ^ (1 - 1 / r0) * √D := by positivity
  have h := naturalVariationSeminorm_le_jump_bound a hr0 hD hr hjump
  rw [ennreal_root_constant_eq hC hq hrpos] at h
  simpa [mul_assoc, mul_left_comm, mul_comm] using h
end Auto
