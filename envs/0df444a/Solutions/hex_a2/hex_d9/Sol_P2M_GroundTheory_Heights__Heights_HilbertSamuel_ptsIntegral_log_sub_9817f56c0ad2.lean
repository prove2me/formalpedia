-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptsIntegral_log_sub_9817f56c0ad2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:06:39.274136+00:00
-- url     : https://prove2.me/submissions/7d848e39-b31d-4d41-bf2e-cad23c4fcfbf

import Mathlib
import Definitions.hex_41.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockDefectMetricChange
import Definitions.hex_06.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockRealGramComparison
import Definitions.hex_0e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockComplexGramMetricChange
import Definitions.hex_62.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMixedIntegral
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_17.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockDefectMetricChange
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
import Theorems.hex_48.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_one_homog
import Theorems.hex_04.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_ptsIntegral_neg
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (hInt : PtsIntegrableStatement) {P : Ideal (MRing ι)} {e : ℕ}
    (hP : IsArithVar P (e + 1)) (L : Fin e → HermLine ι) (hL : ∀ j, IsSmoothHerm (L j))
    (B₀ B₁ : HermLine ι) (h₀ : IsSmoothHerm B₀) (h₁ : IsSmoothHerm B₁) (h₀a : B₀.a = 0) (h₁a : B₁.a = 0)
    (g : ((Σ k, ι k) → ℂ) → ℝ) (hg : ∀ z ∈ mcPts P, g z = Real.log (B₁.h z) - Real.log (B₀.h z)) :
    ptsIntegral P (pot L) (fun z => Real.log (B₁.h z)) - ptsIntegral P (pot L) (fun z => Real.log (B₀.h z)) =
      ptsIntegral P (pot L) g := by
  classical
  have hl : ∀ B : HermLine ι, (fun z => Real.log (B.h z)) = fun z => - logNorm B 1 z := by
    intro B
    funext z
    simp [logNorm, Real.log_inv]
  have hP1 : (1 : MRing ι) ∉ P := fun h1 => hP.2.1.1.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have hsec : ∀ B : HermLine ι, B.a = 0 → IsSectionOn P B 1 := fun B hB =>
    ⟨0, fun k => by simp [hB], tele_one_homog, hP1⟩
  rw [hl B₁, hl B₀, tele_ptsIntegral_neg, tele_ptsIntegral_neg]
  unfold ptsIntegral
  split_ifs with hΨ
  · have hΨg : IsGoodProj P hΨ.choose := hΨ.choose_spec
    unfold ptsIntegralAt
    rw [neg_sub_neg, ← integral_sub (hInt K ι P e _ L B₀ 1 hP hΨg hL h₀ (hsec B₀ h₀a))
      (hInt K ι P e _ L B₁ 1 hP hΨg hL h₁ (hsec B₁ h₁a))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← finsum_mem_sub_distrib _ _ (fibreFinite K ι P e _ hP hΨg y)]
    refine finsum_mem_congr rfl fun w _ => ?_
    unfold sheetDensity
    split_ifs with hγ
    · have hz : hγ.choose y ∈ mcPts P := hγ.choose_spec.2.self_of_nhds.2.1
      rw [hg _ hz]
      simp only [logNorm, map_one, norm_one, one_div, Real.log_inv]
      ring
    · simp
  · simp
end GroundTheory.Heights₂.Heights.HilbertSamuel
