-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_eq_laplacian_32a06e3c8453
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:37:03.37216+00:00
-- url     : https://prove2.me/submissions/a6268bed-6e68-4270-97b6-edca0b974f7e

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_e2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PCompactPairCurveForm
import Theorems.hex_a3.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_fderiv_comp_coord_zero_b0758a840c64
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped ComplexConjugate
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    ddcDensity f z = (2 * Real.pi)⁻¹ * InnerProductSpace.laplacianWithin f Set.univ z := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdc : ∀ c : ℂ, Differentiable ℝ (fun x => fderiv ℝ f x c) := fun c x =>
    (hd2 x).clm_apply (differentiableAt_const c)
  have hdd : ∀ c v : ℂ, fderiv ℝ (fun x => fderiv ℝ f x c) z v = fderiv ℝ (fderiv ℝ f) z v c := by
    intro c v
    rw [fderiv_clm_apply (hd2 z) (differentiableAt_const c)]
    simp

  have hof : ∀ x : ℂ, HasFDerivAt (fun y : ℂ => ((f y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x := fun x =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hd x).hasFDerivAt
  set g : ℂ → ℂ := fun x => (1 / 2 : ℂ) *
    (((fderiv ℝ f x 1 : ℝ) : ℂ) + Complex.I * ((fderiv ℝ f x Complex.I : ℝ) : ℂ)) with hg
  have hbar : (fun w : Fin 1 → ℂ => wirtingerBar (fun u : Fin 1 → ℂ => ((f (u 0) : ℝ) : ℂ)) 0 w) =
      fun w => g (w 0) := by
    funext w
    rw [wirtingerBar, fderiv_comp_coord_zero _ w (hof (w 0)).differentiableAt,
      fderiv_comp_coord_zero _ w (hof (w 0)).differentiableAt, (hof (w 0)).fderiv]
    simp [hg]

  have hga : ∀ c : ℂ, HasFDerivAt (fun x => ((fderiv ℝ f x c : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun x => fderiv ℝ f x c) z)) z := fun c =>
    Complex.ofRealCLM.hasFDerivAt.comp z (hdc c z).hasFDerivAt
  have hgd : HasFDerivAt g ((1 / 2 : ℂ) • (Complex.ofRealCLM.comp
      (fderiv ℝ (fun x => fderiv ℝ f x 1) z) + Complex.I • Complex.ofRealCLM.comp
      (fderiv ℝ (fun x => fderiv ℝ f x Complex.I) z))) z :=
    ((hga 1).add ((hga Complex.I).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  unfold ddcDensity
  rw [hbar, wirtinger, fderiv_comp_coord_zero g _ hgd.differentiableAt,
    fderiv_comp_coord_zero g _ hgd.differentiableAt, hgd.fderiv]
  simp only [InnerProductSpace.laplacianWithin_univ,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  simp [hdd]
  field_simp
end GroundTheory.Heights₂.Heights.FlagBundles
