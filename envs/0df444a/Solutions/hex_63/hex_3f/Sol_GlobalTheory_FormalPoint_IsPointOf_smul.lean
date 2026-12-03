-- Prove2me | solution 1 for GlobalTheory.FormalPoint.IsPointOf.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:45:53.00535+00:00
-- url     : https://prove2.me/submissions/97829ebb-feda-4677-831b-70a0ba331ef8

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_50.hex_7b.Thm_GlobalTheory_FormalPoint_exists_lift_fstG
import Theorems.hex_32.hex_8d.Thm_GlobalTheory_FormalPoint_eq_of_map_fstG
import Theorems.hex_03.hex_b2.Thm_GlobalTheory_FormalPoint_isPointOf_iff
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_05.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hOv_pG
import Theorems.hex_23.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_tLin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {T : Over (Spec (CommRingCat.of R))}
variable {U}
namespace GlobalTheory.FormalPoint
namespace IsPointOf
theorem _root_.solution (hG : GlobalFnsSt) {O : Type} [Ring O] [StarRing O] [Module O D.toPre.X]
    {ιD : D.OAct O} {ιA : A.OAct O} {ιG : RingAct G O} (hO : U.OLinear O ιD ιA ιG) (a : O)
    {g g' : GtPt D.toPre T} {x : T ⟶ G} (hx : IsPointOf U g x) (h : IsSmulPt ιD a g g') :
    IsPointOf U g' (x ≫ ιG.act a) := by
  have := ιD.onB.hom a
  have := ιD.onB.hom (star a)
  have hr := ιD.onB.rosati (star a)
  rw [star_star] at hr
  obtain ⟨u, hu, u₀⟩ := exists_ros hG D.toPre.P.isAb D.toPre.P.isLB _ _ hr
  rw [isPointOf_iff] at hx ⊢
  intro e Z r y hy
  obtain ⟨b, hb⟩ := exists_lift_fstG (r ≫ x)
  have hf : TLinPf.hOv ιG e a ≫ fstG I e G = fstG I e G ≫ ιG.act a :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  obtain rfl : y = b ≫ (Over.pullback (thick R I e)).map (ιG.act a) :=
    eq_of_map_fstG (by rw [hy, Functor.map_comp, Category.assoc, hf, reassoc_of% hb])
  obtain ⟨b₁, b₂⟩ := hx e Z r b hb
  refine ⟨?_, fun χ z J hJ => ?_⟩
  · rw [TorusCoord.im, Functor.map_comp, Category.assoc, TLinPf.hOv_pG U ιD ιG e a (hO.q_lin e), h.1,
      ← Category.assoc, ← Category.assoc r, ← b₁]
  · have e₁ := val_corr hJ (TLinPf.tLin_of hG R I O D A G U ιD ιA ιG hO e a u hu u₀ χ)
      ((Over.map (thick R I e)).map b).left
    have e₂ := val_corr hJ (h.2 u hu u₀ χ) r.left
    have e₃ : ((Over.map (thick R I e)).map b).left ≫ (lift (cP D.toPre _ χ) (U.gt e).pG).left =
        r.left ≫ (lift (cP D.toPre T χ) g.b).left := by
      rw [← Over.comp_left, ← Over.comp_left, comp_lift, comp_lift, comp_cP, comp_cP, ← b₁]
    refine ((val_pull hJ _ _ _).symm.trans e₁.symm).trans (Eq.trans ?_ e₂)
    refine (val_mul hJ _ _ _).trans (Eq.trans (congrArg₂ (· * ·) (b₂ _ z J hJ) ?_) (val_mul hJ _ _ _).symm)
    exact (val_pull hJ _ _ _).trans ((congrArg (fun q => val u q z J) e₃).trans (val_pull hJ _ _ _).symm)
end IsPointOf
end GlobalTheory.FormalPoint
