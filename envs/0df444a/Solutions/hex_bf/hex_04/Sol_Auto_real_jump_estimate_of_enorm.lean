-- Prove2me | solution 1 for Auto.real_jump_estimate_of_enorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:19:25.07537+00:00
-- url     : https://prove2.me/submissions/88b80108-9800-4004-b09e-496ae3174be5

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
public import Theorems.hex_80.hex_ca.Thm_Auto_ennreal_energy_eq_ofReal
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
    (a : ℕ → B) {r0 D : ℝ} (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal D * ENNReal.ofReal ((L : ℝ) ^ (1 - 2 / r0))) :
    ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0) := by
  intro L hL M hM hMpos
  have h := hjump L hL M hM hMpos
  have hleft : (∑ q : Fin L,
      ‖a (M q.succ) - a (M q.castSucc)‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal (∑ q : Fin L,
        ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℝ)) := by
    simpa only [enorm_eq_nnnorm] using
      (ennreal_energy_eq_ofReal a M (by norm_num : (0 : ℝ) ≤ 2))
  rw [hleft, ← ENNReal.ofReal_mul hD] at h
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD (Real.rpow_nonneg (by positivity) _))).mp
  simpa using h
end Auto
