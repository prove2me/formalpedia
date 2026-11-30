-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceWeightBound_proof_9f6891d410ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:46:06.531906+00:00
-- url     : https://prove2.me/submissions/89b2edac-50c7-4813-bd46-e9da3dac9b09

import Mathlib
import Definitions.hex_e0.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceWeightBound
import Definitions.hex_25.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLogIntegrable
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceWeightBound
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
import Theorems.hex_28.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_abs_chartDens_le_2f3f1c71cee6
import Theorems.hex_92.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_sheetSum_le_mul_0df1d0f6a4b5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceWeightBound
theorem _root_.solution (hL : SliceLogIntegrable.Statement) : SliceWeightBound.Statement := by
  classical
  intro n e h J F u ℓ hJ hF hu hℓ
  set S := J ⊔ Ideal.span {linForm ℓ - 1} with hS
  set g : (Fin n → ℂ) → ℝ := fun x => Real.log (h.dualNorm x) - Real.log ‖linEval u x‖ with hg
  set φ : Fin (e + 1) → (Fin n → ℂ) → ℝ := fun _ x => Real.log (h.dualNorm x) with hφ
  by_cases hA : ∃ A : Matrix (Fin (e + 1)) (Fin n) ℂ, IsFiniteProjection S A
  · refine ⟨∫ y, chartAbsDens S hA.choose g φ y, fun w M _ hwM => ?_⟩
    have hM : 0 ≤ M := (abs_nonneg _).trans (hwM 0)
    have hint := hL n e h J F u ℓ hA.choose hJ hF hu hℓ hA.choose_spec
    have hpt : ∀ y, ‖chartDens S hA.choose (fun x => g x * w x) φ y‖ ≤
        M * chartAbsDens S hA.choose g φ y := by
      intro y
      refine (Real.norm_eq_abs _ ▸ abs_chartDens_le _ _ _ _ y).trans ?_
      refine sheetSum_le_mul (IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hA.choose_spec y) M _ _ ?_
      intro x _ s _
      rw [abs_mul, abs_mul, abs_mul]
      have := hwM x
      calc |g x| * |w x| * |ReciprocityTheory.AnForm.maDens (fun k => φ k ∘ s) y|
          = |w x| * (|g x| * |ReciprocityTheory.AnForm.maDens (fun k => φ k ∘ s) y|) := by ring
        _ ≤ M * (|g x| * |ReciprocityTheory.AnForm.maDens (fun k => φ k ∘ s) y|) :=
          mul_le_mul_of_nonneg_right this (by positivity)
    have hb := norm_integral_le_of_norm_le (hint.const_mul M) (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul, Real.norm_eq_abs] at hb
    simp only [varInt, dif_pos hA, chartInt]
    linarith
  · refine ⟨0, fun w M _ hwM => ?_⟩
    simp only [varInt, dif_neg hA, abs_zero, zero_mul, le_refl]
end SliceWeightBound
end GroundTheory.Heights₂.Heights
