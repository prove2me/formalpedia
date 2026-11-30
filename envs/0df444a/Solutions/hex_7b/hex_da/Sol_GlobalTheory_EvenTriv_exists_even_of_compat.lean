-- Prove2me | solution 1 for GlobalTheory.EvenTriv.exists_even_of_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:45:06.289062+00:00
-- url     : https://prove2.me/submissions/1702668c-bd03-4710-801f-dc798ff9548b

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_c9.hex_9e.Thm_GlobalTheory_EvenTriv_prod_u
import Theorems.hex_05.hex_55.Thm_GlobalTheory_CubTrivTorus_prod_biTriv
import Theorems.hex_db.hex_22.Thm_GlobalTheory_CubTrivTorus_prod_cubTriv
import Theorems.hex_12.hex_a7.Thm_GlobalTheory_UU_BiTriv_val_one_left
import Theorems.hex_81.hex_f5.Thm_GlobalTheory_UU_BiTriv_val_one_right
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTriv
open GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
namespace GlobalTheory.EvenTriv
theorem _root_.solution (P : CP G) (i j : H ⟶ G) [IsMonHom i]
    (hj : ∀ (T : Over S) (x y : T ⟶ H), (x * y) ≫ j = (x ≫ j) * (y ≫ j))
    {u : LB.Gen (LB.LinComb P.L.L (uφ i j) uε)} (hu : u.IsGen)
    (hc : ∀ (T : Over S) (z : T.left) (J), Good P.L.L z J → Compat (cubV P.c z J) (fun x : T ⟶ G => val P.sym x.left z J)
      (fun x : T ⟶ H => x ≫ i) (· ≫ j) (fun x => val u x.left z J))
    (s : BiTriv P.c i) : ∃ σ : CubTriv P.c i, σ.Even := by
  obtain ⟨t, ht, hv⟩ := exists_gen P.L.isLB (φ' := ![i.left, (1 : H ⟶ G).left]) (ε' := ![1, -1]) (fun V _ k => by
      have e₁ := CubTrivTorus.prod_cubTriv i (𝟙 H) k
      have e₂ := prod_u i j (𝟙 H) k
      simp only [Over.id_left, Category.id_comp] at e₁ e₂
      refine (DVR.prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := V) _ (CubTrivTorus.prod_biTriv i (𝟙 H) j k)
        (DVR.prod_neg _ _ e₂)).trans (Eq.trans ?_ e₁.symm)
      apply Additive.ofMul.injective
      simp only [Category.id_comp, ofMul_mul, ofMul_inv, ofMul_zpow]
      abel)
    (LB.mulGen P.L.L _ _ _ _ (LB.pullGen P.L.L _ _ s.s (lift (𝟙 H) j).left) (LB.invGen P.L.L _ _ u))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ s.gen _) (DVR.invGen_isGen _ _ _ _ hu))
  have hσ : ∀ (T : Over S) (z : T.left) (J), Good P.L.L z J → ∀ x : T ⟶ H,
      val t x.left z J = val s.s (lift x (x ≫ j)).left z J * (val u x.left z J)⁻¹ := fun T z J hJ x => by
    refine (hv _ _ z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_pull hJ _ _ _).trans ?_)
      (val_inv _ _)))
    rw [← Over.comp_left, comp_lift, Category.comp_id]
  refine ⟨⟨t, ht, fun T x y v z J hJ => ?_⟩, fun T x z J hJ => ?_⟩
  · exact Compat.cub (postHom i T) (MonoidHom.mk' (· ≫ j) (hj T)) (s := fun a p => val s.s (lift a p).left z J)
      (hc T z J hJ) (fun a a' p => s.law1 T a a' p z J hJ) (fun a p q => s.law2 T a p q z J hJ)
      (σ := fun a => val t a.left z J) (hσ T z J hJ) x y v
  · exact Compat.ev (postHom i T) (MonoidHom.mk' (· ≫ j) (hj T)) (s := fun a p => val s.s (lift a p).left z J)
      (hc T z J hJ) (fun a a' p => s.law1 T a a' p z J hJ) (fun a p q => s.law2 T a p q z J hJ)
      (s.val_one_left hJ) (s.val_one_right hJ) (σ := fun a => val t a.left z J) (hσ T z J hJ) x
end GlobalTheory.EvenTriv
