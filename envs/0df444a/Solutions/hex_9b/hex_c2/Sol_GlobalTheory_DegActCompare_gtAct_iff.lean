-- Prove2me | solution 1 for GlobalTheory.DegActCompare.gtAct_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:12.915533+00:00
-- url     : https://prove2.me/submissions/92ba9d6b-70d4-4dab-8dcf-d207dd58e563

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_92.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ros_swap
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DegActCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R]
variable {O : Type} [CommRing O] [StarRing O] {D : DegPre R} [Module O D.X]
variable {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.DegActCompare
theorem _root_.solution (oa : D.OAct O) (a : O) (g g' : GtPtF D F) :
    GtAct oa a g g' ↔ TorusGraphMaps.GtSmul oa a g g' := by
  have hG := GlobalTheory.globalFns_holds
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  refine and_congr Iff.rfl ?_
  have vu : ∀ {f f' : D.P.A ⟶ D.P.A} (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A f f') rosatiε))
      {y : (TF (R := R) F).left} {J}, Good D.P.L y J → ∀ x w : TF (R := R) F ⟶ D.P.A,
      val (LB.pullGen D.P.L _ _ u (lift x w).left) (𝟙 _) y J = val₂ u y J x w := fun u y J hJ x w => by
    rw [val_pull hJ, Category.id_comp]; rfl
  constructor
  · intro h
    have hr := oa.onB.rosati (star a)
    rw [star_star] at hr
    obtain ⟨u₁, h₁, n₁⟩ := exists_ros hG D.P.isAb D.P.isLB _ _ hr
    obtain ⟨u₂, h₂, n₂⟩ := exists_ros hG D.P.isAb D.P.isLB _ _ (oa.onB.rosati a)
    refine ⟨u₂, ⟨h₂, n₂⟩, fun χ => corr_of_val D.P.isLB fun y J hJ => ?_⟩
    have e := val_corr hJ (h u₁ h₁ n₁ χ) (𝟙 _)
    rw [val_mul hJ, vu u₁ hJ] at e
    rw [val_mul hJ, vu u₂ hJ, DVR.ros_swap hG D.P.isAb D.P.isLB _ _ u₁ h₁ n₁ u₂ h₂ n₂ hJ, ← e,
      mul_inv_cancel_right]
  · rintro ⟨u₂, ⟨h₂, n₂⟩, h⟩ u₁ h₁ n₁ χ
    refine corr_of_val D.P.isLB fun y J hJ => ?_
    have e := val_corr hJ (h χ) (𝟙 _)
    rw [val_mul hJ, vu u₂ hJ, DVR.ros_swap hG D.P.isAb D.P.isLB _ _ u₁ h₁ n₁ u₂ h₂ n₂ hJ] at e
    rw [val_mul hJ, vu u₁ hJ, ← e, inv_mul_cancel_right]
end GlobalTheory.DegActCompare
