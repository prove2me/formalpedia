-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.pull_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:30:44.766161+00:00
-- url     : https://prove2.me/submissions/9d5713e3-f873-40c4-94e3-3cf095afc934

import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_ca.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ppow
import Theorems.hex_cd.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_fam
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_44.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ros_add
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
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X]
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)} {F : Type} [Field F]
  [Algebra (FractionRing V) F] {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
set_option maxHeartbeats 800000
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) (oa : D.toPre.OAct O) (a : O) (N k : ℕ) (χ : D.toPre.X)
    (u₁ : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a)) rosatiε)) (hu₁ : u₁.IsGen)
    (n₁ : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u₁ (zero2 D.toPre.P.A)) (LB.oneGen D.toPre.P.L))
    (s : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 3) ![(𝟙 D.toPre.P.A : D.toPre.P.A ⟶ D.toPre.P.A).left, (oa.onB.act a).left,
      (1 : D.toPre.P.A ⟶ D.toPre.P.A).left] ![(N + 1 : ℕ), -1, -(N : ℤ)])) (hs : s.IsGen)
    (s₁ : ∀ (T : Over (Sp V)) (z : T.left) (J), Good D.toPre.P.L z J → val s (1 : T ⟶ D.toPre.P.A).left z J = 1)
    (u : LB.Gen (LB.LinComb D.toPre.P.L (pullφ D F oa a χ) (pullε k (N + 1)))) (hu : u.IsGen)
    (hc : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u (DegPre.zF D.toPre F).left)
      (LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N + 1 - 1))) (jFK (R := V) F)))
    {T : Over (Sp V)} (ρ : T ⟶ DegPre.BF D.toPre F) {z : T.left} {J} (hJ : Good D.toPre.P.L z J) :
    val u ρ.left z J = val s (ρ ≫ DegPre.prB D.toPre F).left z J ^ k *
      val₂ u₁ z J (cP D.toPre T χ) (ρ ≫ DegPre.prB D.toPre F) *
      val D.toPre.rigK ((ρ ≫ fst _ _).left ≫ jFK (R := V) F) z J ^ (k * N) := by
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have ev : ∀ {T : Over (Sp V)} (ρ : T ⟶ DegPre.BF D.toPre F) {z : T.left} {J}, Good D.toPre.P.L z J →
      val (LB.mulGen D.toPre.P.L _ _ _ _ (LB.mulGen D.toPre.P.L _ _ _ _
        (GeneratorPullback.powGen D.toPre.P.L _ _ (LB.pullGen D.toPre.P.L _ _ s (DegPre.prB D.toPre F).left) k)
        (LB.pullGen D.toPre.P.L _ _ u₁ (lift (cP D.toPre _ χ) (DegPre.prB D.toPre F)).left))
        (GeneratorPullback.powGen D.toPre.P.L _ _ (LB.pullGen D.toPre.P.L _ _ D.toPre.rigK
          ((fst (TF (R := V) F) D.toPre.P.A).left ≫ jFK (R := V) F)) (k * N))) ρ.left z J =
      val s (ρ ≫ DegPre.prB D.toPre F).left z J ^ k * val₂ u₁ z J (cP D.toPre T χ) (ρ ≫ DegPre.prB D.toPre F) *
        val D.toPre.rigK ((ρ ≫ fst _ _).left ≫ jFK (R := V) F) z J ^ (k * N) := fun ρ z J hJ => by
    rw [val_mul hJ, val_mul hJ, val_pow, val_pow, val_pull hJ, val_pull hJ D.toPre.rigK, val_ros _ _ hJ, comp_cP,
      ← Category.assoc]; rfl
  have z₁ : DegPre.zF D.toPre F ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have z₂ : DegPre.zF D.toPre F ≫ DegPre.prB D.toPre F = 1 := lift_snd _ _
  refine (gen_unique' D.toPre.P.isLB (fun U _ h => ?_) (fst (TF (R := V) F) D.toPre.P.A).left (DegPre.zF D.toPre F).left
    (congrArg (fun q => q.left) z₁) (surj_appTop D.toPre F hG) hu
    (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (powGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hs _) _)
      (pullGen_isGen _ _ _ _ hu₁ _)) (powGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ D.toPre.rig_gen _) _) _))
    (fun y I hI => ?_) _ ρ.left z J hJ).trans (ev ρ hJ)
  · have p₁ := prod_fam D.toPre F (𝟙 _) (star a • χ) (k * (N + 1)) h
    have p₂ := prod_fam D.toPre F (aF D F oa a) χ k h
    have cf : cP D.toPre (DegPre.BF D.toPre F) (star a • χ) = cP D.toPre _ χ ≫ oa.onB.act (star a) := by
      rw [cP, oa.c_lin, ← Category.assoc]; rfl
    have af : aF D F oa a ≫ DegPre.prB D.toPre F = DegPre.prB D.toPre F ≫ oa.onB.act a := lift_snd _ _
    simp only [Over.id_left, Category.id_comp] at p₁
    rw [cf] at p₁
    rw [af] at p₂
    have q₁ : ∏ i : Fin 3, h ((DegPre.prB D.toPre F).left ≫ (![(𝟙 D.toPre.P.A : D.toPre.P.A ⟶ D.toPre.P.A).left,
        (oa.onB.act a).left, (1 : D.toPre.P.A ⟶ D.toPre.P.A).left] : Fin 3 → _) i) ^ (![(N + 1 : ℕ), -1, -(N : ℤ)] : Fin 3 → ℤ) i =
        h (DegPre.prB D.toPre F).left ^ ((N + 1 : ℕ) : ℤ) * h (DegPre.prB D.toPre F ≫ oa.onB.act a).left ^ (-1 : ℤ) *
          h (1 : DegPre.BF D.toPre F ⟶ D.toPre.P.A).left ^ (-(N : ℤ)) := by
      rw [Fin.prod_univ_three]
      show h (DegPre.prB D.toPre F ≫ 𝟙 _).left ^ _ * h (DegPre.prB D.toPre F ≫ oa.onB.act a).left ^ _ *
        h (DegPre.prB D.toPre F ≫ 1).left ^ _ = _
      rw [Category.comp_id, MonObj.comp_one]; rfl
    have q₂ : ((fst (TF (R := V) F) D.toPre.P.A).left ≫ jFK (R := V) F) ≫ (toUnit (TK V)).left ≫ eSec D.toPre.P.A =
        (1 : DegPre.BF D.toPre F ⟶ D.toPre.P.A).left := by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eSec D.toPre.P.A) ?_)
      exact (Category.assoc _ _ _).trans (Over.w (fst (TF (R := V) F) D.toPre.P.A))
    refine (prod_sum₂ (K := Fin 3 ⊕ Fin 6) (K' := PUnit) (U := U) _ (prod_sum₂ (K := Fin 3) (K' := Fin 6) (U := U) _
      (ppow _ _ k q₁) (prod_ros _ _ (cP D.toPre _ χ) (DegPre.prB D.toPre F) h))
      (ppow _ _ (k * N) (c := h (1 : DegPre.BF D.toPre F ⟶ D.toPre.P.A).left)
        ((Fintype.prod_unique _).trans ((zpow_one _).trans (congrArg h q₂))))).trans
      (Eq.trans ?_ (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ p₁ (prod_neg _ _ p₂)).symm)
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
    push_cast
    module
  · have C : IsCub (cubV D.toPre.cub (T := TF (R := V) F) y I) := isCub_cubV D.toPre.cub hI
    have a₁ := val_corr hI hc (𝟙 _)
    rw [val_pull hI, Category.id_comp, val_pull hI, val_pow] at a₁
    have e := (ros_add D.toPre.cub hG D.toPre.P.isAb _ _ u₁ hu₁ n₁ (T := TF (R := V) F) hI 1 1 (cP D.toPre _ χ)).2
    rw [_root_.mul_one, MonObj.one_comp (oa.onB.act a), C.face₃, C.face₃, _root_.mul_one, _root_.one_mul] at e
    refine a₁.trans (Eq.trans ?_ (ev (DegPre.zF D.toPre F) hI).symm)
    rw [z₁, z₂, s₁ _ y I hI, mul_eq_left.1 e.symm, one_pow, _root_.one_mul, _root_.one_mul]
    rfl
end ReciprocityTheory.ChartRestriction.G.DVR
