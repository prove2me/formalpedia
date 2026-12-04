-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.blTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:32.443234+00:00
-- url     : https://prove2.me/submissions/bddbef31-4dcc-4672-9002-3f0e93503390

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_84.hex_a0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_ProjProd
import Definitions.hex_3b.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_CrossOfRel
import Definitions.hex_cd.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpOff
import Definitions.hex_40.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpSmooth
import Definitions.hex_9c.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_ExSmooth
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_76.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpTop
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_dc.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_succ
import Theorems.hex_af.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_zero
import Theorems.hex_e3.hex_67.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_zero_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_12.hex_bc.Thm_UpperTheory_Gal_KunnethLefschetz_G_blEmb
import Theorems.hex_51.hex_8c.Thm_UpperTheory_Gal_KunnethLefschetz_G_blOff
import Theorems.hex_29.hex_68.Thm_UpperTheory_Gal_KunnethLefschetz_G_blSmooth
import Theorems.hex_60.hex_43.Thm_UpperTheory_Gal_KunnethLefschetz_G_exSmooth
import Theorems.hex_32.hex_f7.Thm_UpperTheory_Gal_KunnethLefschetz_G_projProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_zero_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor UpperTheory.Gal.DifferentialFormSections
open FunctorialResolution.Blowup
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution :
    UpperTheory.Gal.KunnethLefschetz.G.BlowUpTop := by
  intro R _ _ Z d _ hZ
  have hprop := (UpperTheory.Gal.KunnethLefschetz.G.projProd R (Over.hom Z) (Over.hom Z) hZ).2.2
  haveI : IsSeparated (Over.hom Z) := inferInstance
  haveI : LocallyOfFiniteType (Over.hom Z) := inferInstance
  have hXX : IsProjOver (Over.hom (UpperTheory.Gal.KunnethLefschetz.G.XX Z)) :=
    (UpperTheory.Gal.KunnethLefschetz.G.projProd R (Over.hom Z) (Over.hom Z) hZ).1 hZ
  obtain ⟨Y, πl, hπ⟩ := exists_isBlowupAlongIdealSheaf (UpperTheory.Gal.KunnethLefschetz.G.XX Z).left
    (Scheme.Hom.ker (Over.Hom.left (UpperTheory.Gal.KunnethLefschetz.G.dg Z)))
  let W : Sch R := Over.mk (πl ≫ Over.hom (UpperTheory.Gal.KunnethLefschetz.G.XX Z))
  let π : W ⟶ UpperTheory.Gal.KunnethLefschetz.G.XX Z := Over.homMk πl rfl
  have hBl : UpperTheory.Gal.KunnethLefschetz.G.IsBl π := hπ
  have hW : IsProjOver (Over.hom W) := by
    obtain ⟨M, f, h, hci⟩ :=
      UpperTheory.Gal.KunnethLefschetz.G.blEmb R (Over.hom (UpperTheory.Gal.KunnethLefschetz.G.XX Z)) hXX _ πl hπ
    have hstr : IsProjOver (PSpace.str R M) := ⟨M, 𝟙 _, inferInstance, by simp⟩
    have hP := (UpperTheory.Gal.KunnethLefschetz.G.projProd R (Over.hom (UpperTheory.Gal.KunnethLefschetz.G.XX Z))
      (PSpace.str R M) hXX).1 hstr
    have h2 := (UpperTheory.Gal.KunnethLefschetz.G.projProd R _ (πl ≫ Over.hom (UpperTheory.Gal.KunnethLefschetz.G.XX Z)) hP).2.1 _ hci
    rw [pullback.lift_fst_assoc] at h2
    exact h2
  have hoff := UpperTheory.Gal.KunnethLefschetz.G.blOff R π hBl
  have hEx : IsProjOver (Over.hom (UpperTheory.Gal.KunnethLefschetz.G.Ex π)) := by
    have h2 := (UpperTheory.Gal.KunnethLefschetz.G.projProd R (Over.hom W) (Over.hom (UpperTheory.Gal.KunnethLefschetz.G.Ex π)) hW).2.1
      _ hoff.2.1
    rwa [Over.w] at h2
  have hsm := UpperTheory.Gal.KunnethLefschetz.G.blSmooth R (d + 1) π hBl
  have hex := UpperTheory.Gal.KunnethLefschetz.G.exSmooth R d π hBl
  refine ⟨W, π, hBl, hXX, hW, hEx, ?_, hsm.2, ?_⟩
  · haveI : SmoothOfRelativeDimension (d + 1) (pullback.fst (Over.hom Z) (Over.hom Z)) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (d + 1))
        (self := smoothOfRelativeDimension_isStableUnderBaseChange (d + 1))
        (IsPullback.of_hasPullback (Over.hom Z) (Over.hom Z)).flip inferInstance
    show SmoothOfRelativeDimension (d + 1 + (d + 1))
      (pullback.fst (Over.hom Z) (Over.hom Z) ≫ Over.hom Z)
    infer_instance
  · haveI := hex.1
    rw [← Over.w (UpperTheory.Gal.KunnethLefschetz.G.exG π)]
    infer_instance
end UpperTheory.Gal.KunnethLefschetz.G
