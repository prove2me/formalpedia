-- Prove2me | solution 1 for GlobalTheory.ConstGrp.isSmulPt_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:40:11.617345+00:00
-- url     : https://prove2.me/submissions/e94a7749-3095-4433-a1b4-7917a5654914

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Theorems.hex_4e.hex_13.Thm_GlobalTheory_ConstGrp_push_injective
import Theorems.hex_bb.hex_9f.Thm_GlobalTheory_ConstGrp_push_act
import Theorems.hex_c3.hex_96.Thm_GlobalTheory_ConstGrp_ros_push
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstGrp
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {f : Sp R ⟶ Sp R₀} {φ : D.P.A.left ⟶ D₀.P.A.left} (gp : IsGrpPullback D.P.A D₀.P.A f φ)
  (w : LB.Iso D.P.L (D₀.P.L.pull φ)) (e : D₀.X → D.X) {T : Over (Sp R)} {F : Type} [Field F]
  [Algebra (FractionRing R₀) F] (ρ : Over.mk (T.hom ≫ f) ⟶ TF (R := R₀) F)
variable {gp w e ρ}
namespace GlobalTheory.ConstGrp
theorem _root_.solution (hG : GlobalFnsSt) (hw : PGen w)
    (hc : ∀ x, pushHom gp T (cP D T (e x)) = ρ ≫ cP D₀ _ x) (he : Function.Surjective e)
    {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D₀.X] (oa : D.OAct O) (oa₀ : D₀.OAct O)
    (hl : ∀ (a : O) x, e (a • x) = a • e x) (ho : ∀ a, (oa.onB.act a).left ≫ φ = φ ≫ (oa₀.onB.act a).left) (a : O)
    {g g' : GtPt D T} {g₀ g₀' : GtPtF D₀ F} (r : Rel gp w e ρ g g₀) (r' : Rel gp w e ρ g' g₀')
    (h₀ : GtAct oa₀ a g₀ g₀') : FormalPoint.IsSmulPt oa a g g' := by
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have := oa₀.onB.hom a
  have := oa₀.onB.hom (star a)
  have hr := oa₀.onB.rosati (star a)
  rw [star_star] at hr
  obtain ⟨u₀, hu₀, n₀⟩ := exists_ros hG D₀.P.isAb D₀.P.isLB _ _ hr
  have hb : g'.b = g.b ≫ oa.onB.act a := push_injective gp T (by
    rw [push_act gp (ho a), r.1, r'.1, h₀.1, Category.assoc])
  refine ⟨hb, fun u hu n χ => corr_of_val D.P.isLB fun z J' hJ' => ?_⟩
  obtain ⟨x, rfl⟩ := he χ
  obtain ⟨J, hJ⟩ := TLinPf.idx_exists D₀.P.L D₀.P.isLB z
  have v₀ : val (LB.pullGen D₀.P.L _ _ u₀ (lift (DegPre.cF D₀ F x) g₀.b).left) ρ.left z J =
      val₂ u₀ (T := Over.mk (T.hom ≫ f)) z J (ρ ≫ cP D₀ _ x) (ρ ≫ g₀.b) := by
    refine (val_pull hJ _ _ _).trans ?_
    rw [← Over.comp_left, comp_lift]; rfl
  have k := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl v₀)).symm.trans
    (val_corr hJ (h₀.2 u₀ hu₀ n₀ x) ρ.left)
  have c := ros_push gp hG D.P.isAb D₀.P.isLB D.P.isLB hw (ho (star a)) (ho a) u₀ hu₀ n₀ u hu n (cP D T (e x)) g.b
    hJ hJ' _ (fun _ => rfl)
  rw [hc, r.1] at c
  have b := r.2 (star a • x) z J J' hJ hJ' _ (fun _ => rfl)
  have b' := r'.2 x z J J' hJ hJ' _ (fun _ => rfl)
  have k' := (congrArg₂ (· * ·) b c).symm.trans (k.trans b')
  have cf : cP D T (star a • e x) = cP D T (e x) ≫ oa.onB.act (star a) := by
    rw [cP, oa.c_lin, ← Category.assoc]; rfl
  have v : val (LB.pullGen D.P.L _ _ u (lift (DegPre.cT D T (e x)) g.b).left) (𝟙 _) z J' =
      val₂ u z J' (cP D T (e x)) g.b := by
    refine (val_pull hJ' _ _ _).trans ?_
    rw [Category.id_comp]; rfl
  refine ((val_mul hJ' _ _ _).trans (congrArg₂ (· * ·) rfl v)).trans ?_
  rw [hl] at k'
  generalize val (g'.s (e x)) (𝟙 _) z J' = s' at k' ⊢
  generalize val (g.s (star a • e x)) (𝟙 _) z J' = s at k' ⊢
  rw [hb, cf] at k'
  apply Additive.ofMul.injective
  have k'' := congrArg Additive.ofMul k'
  simp only [ofMul_mul, ofMul_inv] at k'' ⊢
  linear_combination (norm := abel) k''
end GlobalTheory.ConstGrp
