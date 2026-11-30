-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_analyticOnNhd_det_jacC_c0b95f4efb0a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:16:08.265735+00:00
-- url     : https://prove2.me/submissions/0c8bbc2e-e419-4521-b945-2b86bacf98c2

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
theorem _root_.solution {τ : (Fin e → ℂ) → (Fin e → ℂ)} {U : Set (Fin e → ℂ)}
    (hτ : AnalyticOnNhd ℂ τ U) : AnalyticOnNhd ℂ (fun y => (jacC τ y).det) U := by
  intro y hy
  have he : ∀ a k, AnalyticAt ℂ (fun y => jacC τ y a k) y := by
    intro a k
    let L : ((Fin e → ℂ) →L[ℂ] (Fin e → ℂ)) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.apply ℂ (Fin e → ℂ) (Pi.single k 1))
    have h : (fun y => jacC τ y a k) = L ∘ fderiv ℂ τ := by
      funext w
      simp [jacC, L]
    rw [h]
    exact (L.analyticAt _).comp (hτ.fderiv y hy)
  have h : (fun y => (jacC τ y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin e), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, jacC τ y (σ i) i := by
    funext w
    rw [Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  have h2 : (fun y => ∑ σ : Equiv.Perm (Fin e), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, jacC τ y (σ i) i) =
      ∑ σ : Equiv.Perm (Fin e), (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
        ∏ i, fun y => jacC τ y (σ i) i := by
    funext w
    simp [Finset.sum_apply, Finset.prod_apply]
  rw [h, h2]
  exact Finset.analyticAt_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_prod _ fun i _ => he _ _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
