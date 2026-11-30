-- Prove2me | solution 1 for Auto.jump_estimates_imply_variation_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:03:51.753256+00:00
-- url     : https://prove2.me/submissions/c7b84e92-f174-4a51-b0d9-71d206f7f23b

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
public import Theorems.hex_7c.hex_84.Thm_Auto_chain_endpoint_energy_bound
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
    (a : ℕ → B) {D : ℝ} (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / (2 : ℝ))) :
    naturalVariationSeminorm a 2 ≤ ENNReal.ofReal √D := by
  unfold naturalVariationSeminorm
  apply iSup_le
  intro J
  apply iSup_le
  intro N
  rw [ennreal_energy_eq_ofReal a N.1 (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (ENNReal.ofReal (∑ j : Fin J,
      ‖a (N.1 j.succ) - a (N.1 j.castSucc)‖ ^ (2 : ℝ))) ^ (2 : ℝ)⁻¹ ≤
        (ENNReal.ofReal D) ^ (2 : ℝ)⁻¹ :=
      ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal
          (by simpa using chain_endpoint_energy_bound a N.1 hD hjump N.2.1 N.2.2))
        (by norm_num)
    _ = ENNReal.ofReal √D := by
      rw [ENNReal.ofReal_rpow_of_nonneg hD (by norm_num)]
      rw [Real.sqrt_eq_rpow]
      congr 1
      norm_num
end Auto
