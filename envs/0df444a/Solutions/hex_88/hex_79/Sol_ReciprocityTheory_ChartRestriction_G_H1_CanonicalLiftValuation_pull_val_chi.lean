-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftValuation.pull_val_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:56:16.421163+00:00
-- url     : https://prove2.me/submissions/49b9f5f9-d4ee-424f-badb-6d52f719c48d

import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_5c.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftValuation
import Theorems.hex_27.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_H1_CanonicalLiftValuation_ros_snd_one
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_c3.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_fst
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftValuation
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
private theorem formEq_sumElim_pullφ_rosatiφ (oa : D.toPre.OAct O) (a : O) (k N : ℕ) (χ : D.toPre.X) :
    FormEq (Sum.elim (pullφ D F oa a 0) (fun j => (lift (cP D.toPre _ χ) (DegPre.prB D.toPre F)).left ≫
        rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a) j))
      (Sum.elim (pullε k N) rosatiε) (pullφ D F oa a χ) (pullε k N) := by
  intro U _ h
  haveI := oa.onB.hom a
  haveI := oa.onB.hom (star a)
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, pullφ, pullε]
  rw [prod_ros]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, DegPre.famφ, DegPre.famε, Matrix.cons_val_zero,
    Matrix.cons_val_succ, smul_zero]
  have E1 : (padd D.toPre.P.A (DegPre.prB D.toPre F) (toUnit _ ≫ D.toPre.c 0)).left =
      (DegPre.prB D.toPre F).left := by
    congr 1
    change DegPre.prB D.toPre F * cP D.toPre _ 0 = _
    rw [cPoint_zero, _root_.mul_one]
  have E2 : (toUnit (DegPre.BF D.toPre F) ≫ D.toPre.c 0).left =
      (toUnit (DegPre.BF D.toPre F) ≫ η[D.toPre.P.A]).left := by
    congr 1
    exact cPoint_zero (D := D.toPre) _
  have E5 : (cP D.toPre _ χ ≫ oa.onB.act (star a)).left =
      (toUnit (DegPre.BF D.toPre F) ≫ D.toPre.c (star a • χ)).left := by
    congr 1
    rw [oa.c_lin]
    simp [cP]
  have E4 : ((cP D.toPre _ χ ≫ oa.onB.act (star a)) * DegPre.prB D.toPre F).left =
      (padd D.toPre.P.A (DegPre.prB D.toPre F) (toUnit _ ≫ D.toPre.c (star a • χ))).left := by
    congr 1
    change _ = DegPre.prB D.toPre F * (toUnit _ ≫ D.toPre.c (star a • χ))
    rw [mul_comm]
    congr 1
    rw [oa.c_lin]
    simp [cP]
  have E6 : (cP D.toPre _ χ * (DegPre.prB D.toPre F ≫ oa.onB.act a)).left =
      (aF D F oa a).left ≫ (padd D.toPre.P.A (DegPre.prB D.toPre F) (toUnit _ ≫ D.toPre.c χ)).left := by
    rw [← Over.comp_left]
    congr 1
    change _ = aF D F oa a ≫ (DegPre.prB D.toPre F * (toUnit _ ≫ D.toPre.c χ))
    rw [mul_comm]
    first
    | rw [MonObj.comp_mul]
    | rw [comp_mul]
    | rw [Hom.comp_mul]
    simp [aF, cP]
  have E7 : (cP D.toPre (DegPre.BF D.toPre F) χ).left =
      (aF D F oa a).left ≫ (toUnit _ ≫ D.toPre.c χ).left := by
    rw [← Over.comp_left]
    congr 1
    simp [aF, cP]
  have E8 : (DegPre.prB D.toPre F ≫ oa.onB.act a).left = (aF D F oa a).left ≫ (DegPre.prB D.toPre F).left := by
    rw [← Over.comp_left]
    congr 1
    simp [aF]
  have E9 : (aF D F oa a).left ≫ (toUnit (DegPre.BF D.toPre F) ≫ η[D.toPre.P.A]).left =
      (toUnit (DegPre.BF D.toPre F) ≫ η[D.toPre.P.A]).left := by
    rw [← Over.comp_left]
    congr 1
    simp
  rw [E1, E2, E4, E5, E6, E7, E8, E9]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
  abel
end ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftValuation
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftValuation
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
namespace ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftValuation
theorem _root_.solution (hG : GlobalFnsSt) (oa : D.toPre.OAct O) (a : O) (k N : ℕ) (χ : D.toPre.X)
    (u : LB.Gen (LB.LinComb D.toPre.P.L (pullφ D F oa a χ) (pullε k N))) (hu : u.IsGen)
    (hc : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u (DegPre.zF D.toPre F).left)
      (LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N - 1))) (jFK (R := V) F)))
    (u0 : LB.Gen (LB.LinComb D.toPre.P.L (pullφ D F oa a 0) (pullε k N))) (hu0 : u0.IsGen)
    (hc0 : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u0 (DegPre.zF D.toPre F).left)
      (LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N - 1))) (jFK (R := V) F)))
    (r : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a)) rosatiε))
    (hr : r.IsGen)
    (hr0 : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ r (zero2 D.toPre.P.A)) (LB.oneGen D.toPre.P.L))
    (Z : Scheme.{0}) (ρ : Z ⟶ (DegPre.BF D.toPre F).left) (z : Z) (J) (hJ : Good D.toPre.P.L z J) :
    val u ρ z J = val u0 ρ z J *
      val (LB.pullGen D.toPre.P.L _ _ r (lift (cP D.toPre _ χ) (DegPre.prB D.toPre F)).left) ρ z J := by
  haveI := oa.onB.hom a
  haveI := oa.onB.hom (star a)
  refine (gen_unique' D.toPre.P.isLB (formEq_sumElim_pullφ_rosatiφ oa a k N χ) (fst (TF (R := V) F) D.toPre.P.A).left
    (DegPre.zF D.toPre F).left GC.zF_fst (surj_appTop (D := D.toPre) (F := F) hG) hu
    (mulGen_isGen _ _ _ _ _ _ _ hu0 (pullGen_isGen _ _ _ _ hr _)) ?_ Z ρ z J hJ).trans (val_mul hJ _ _ _)
  intro y J' hJ'
  rw [val_mul hJ']
  have e1 : val u (DegPre.zF D.toPre F).left y J' = val (LB.pullGen D.toPre.P.L _ _
      (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N - 1))) (jFK (R := V) F)) (𝟙 _) y J' := by
    rw [← Category.id_comp (DegPre.zF D.toPre F).left, ← val_pull hJ']
    exact val_corr hJ' hc _
  have e2 : val u0 (DegPre.zF D.toPre F).left y J' = val (LB.pullGen D.toPre.P.L _ _
      (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N - 1))) (jFK (R := V) F)) (𝟙 _) y J' := by
    rw [← Category.id_comp (DegPre.zF D.toPre F).left, ← val_pull hJ']
    exact val_corr hJ' hc0 _
  have hz : DegPre.zF D.toPre F ≫ lift (cP D.toPre _ χ) (DegPre.prB D.toPre F) =
      lift (cP D.toPre (TF (R := V) F) χ) 1 := by
    simp [DegPre.zF, cP, Hom.one_def]
  have e3 : val (LB.pullGen D.toPre.P.L _ _ r (lift (cP D.toPre _ χ) (DegPre.prB D.toPre F)).left)
      (DegPre.zF D.toPre F).left y J' = 1 := by
    rw [val_pull hJ', ← Over.comp_left, hz]
    exact ros_snd_one hG _ _ r hr hr0 hJ' _
  rw [e1, e2, e3]
  exact (_root_.mul_one _).symm
end ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftValuation
