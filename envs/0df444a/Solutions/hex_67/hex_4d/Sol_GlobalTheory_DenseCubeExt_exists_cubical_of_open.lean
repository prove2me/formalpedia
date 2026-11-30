-- Prove2me | solution 1 for GlobalTheory.DenseCubeExt.exists_cubical_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:03.290219+00:00
-- url     : https://prove2.me/submissions/435c0338-bc72-4ef2-b224-bdc3d84aa6c4

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedCubicalSymmetricExtensionNormalB
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueGeneratorExtendDenseProOpenStatement
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCubicalRigidifiedExtension
import Theorems.hex_e7.hex_2e.Thm_GlobalTheory_DenseCubeExt_corr_of_open
import Theorems.hex_47.hex_2d.Thm_GlobalTheory_CubeExtension_geometricallyConnected_tensor
import Theorems.hex_a4.hex_7e.Thm_GlobalTheory_CubeExtension_smooth_tensor
import Theorems.hex_82.hex_61.Thm_GlobalTheory_NormalCubeExt_corr_of_open
import Theorems.hex_21.hex_c1.Thm_GlobalTheory_NormalCubeExt_isCub_formal
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a3.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_oneGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DenseCubeExt
open GlobalTheory.CubTransport GlobalTheory.PolExtension GlobalTheory.CechPic
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable [IsLocallyNoetherian S] (hS : Geo.Tor.IsNormalScheme S) {U : Scheme.{0}} (j : U ⟶ S)
  [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] [Smooth G.hom] [GeometricallyConnected G.hom]
include hS
namespace GlobalTheory.DenseCubeExt
theorem _root_.solution (L : RigLB G) (t : LB.Gen (Theta G L.L)) (ht : t.IsGen)
    (h : ∀ (T : Over U) (z : T.left) (J), Good L.L z J →
      IsCub (thV t (T := Over.mk (T.hom ≫ j)) z J)) : ∃ c : CubicalStr G L, c.t = t := by
  have s₂ := CubeExtension.smooth_tensor G G
  have s₃ := CubeExtension.smooth_tensor G (G ⊗ G)
  have s₄ := CubeExtension.smooth_tensor G (G ⊗ G ⊗ G)
  have c₂ := CubeExtension.geometricallyConnected_tensor G G
  have c₃ := CubeExtension.geometricallyConnected_tensor G (G ⊗ G)
  have c₄ := CubeExtension.geometricallyConnected_tensor G (G ⊗ G ⊗ G)
  let ρ : ∀ T : Over S, Over.mk (pullback.snd T.hom j ≫ j) ⟶ T := fun T =>
    Over.homMk (pullback.fst T.hom j) pullback.condition
  have v : ∀ (T : Over S) (y : (pullback T.hom j :)) J, Good L.L y J →
      ∀ a b c : T ⟶ G, val (LB.pullGen L.L (thφ G (x3 G)) thε t (lift a (lift b c)).left)
        (pullback.fst T.hom j) y J =
        thV t (T := Over.mk (pullback.snd T.hom j ≫ j)) y J (ρ T ≫ a) (ρ T ≫ b) (ρ T ≫ c) := by
    intro T y J hJ a b c
    refine (val_pull hJ _ _ _).trans ?_
    rw [thV, ← comp_lift, ← comp_lift]; rfl
  have e : lift (x3 G 0) (lift (x3 G 1) (x3 G 2)) = 𝟙 (G3 G) := by
    ext <;> simp [x3]
  have v' : ∀ (y : (pullback (G3 G).hom j :)) J,
      val (L := L.L) (φ := thφ G (x3 G)) (ε := thε) t (pullback.fst (G3 G).hom j) y J =
        thV t (T := Over.mk (pullback.snd (G3 G).hom j ≫ j)) y J
          (ρ _ ≫ x3 G 0) (ρ _ ≫ x3 G 1) (ρ _ ≫ x3 G 2) := by
    intro y J
    rw [thV, ← comp_lift, ← comp_lift, e, Category.comp_id]; rfl
  have w : ∀ (V : Type) [CommGroup V] (k : ((G3 G).left ⟶ G.left) → V), ∏ I : thK, k (thφ G (x3 G) I) ^ thε I =
      ∏ I : thK, k ((lift (x3 G 0) (lift (x3 G 1) (x3 G 2))).left ≫ thφ G (x3 G) I) ^ thε I := fun V _ k => by
    rw [e]
    exact Finset.prod_congr rfl fun I _ => congrArg (fun q => k q ^ thε I) (Category.id_comp _).symm
  have g : ∀ {Z : Scheme.{0}} (r : Z ⟶ (G3 G).left), (LB.pullGen L.L (thφ G (x3 G)) thε t r).IsGen := fun r =>
    DVR.pullGen_isGen _ _ _ _ ht r
  refine ⟨⟨t, ht, fun i => corr_of_open hS j (G2 G) L.isLB (fun V _ k => ?_) (g _) (LB.isGen_oneGen _) fun y J hJ => ?_,
    corr_of_open hS j (G3 G) L.isLB (fun V _ k => ?_) ht (g _) fun y J hJ => ?_,
    corr_of_open hS j (G3 G) L.isLB (fun V _ k => ?_) ht (g _) fun y J hJ => ?_,
    corr_of_open hS j (G4 G) L.isLB (fun V _ k => ?_) (DVR.mulGen_isGen _ _ _ _ _ _ _ (g _) (g _))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (g _) (g _)) fun y J hJ => ?_⟩, rfl⟩
  · refine Eq.trans ?_ (Fintype.prod_empty _).symm
    have C := GlobalTheory.NormalCubeExt.isCub_formal (G := G) (G2 G) k
    fin_cases i
    · exact C.face _ _
    · exact C.face₂ _ _
    · exact C.face₃ _ _
  · refine Eq.trans ?_ (val_one _).symm
    have C := h (Over.mk (pullback.snd (G2 G).hom j)) y J hJ
    have o : ρ (G2 G) ≫ pzero G _ = 1 := map_one (preHom (ρ (G2 G)))
    fin_cases i
    · exact (v _ y J hJ _ _ _).trans (by rw [o]; exact C.face _ _)
    · exact (v _ y J hJ _ _ _).trans (by rw [o]; exact C.face₂ _ _)
    · exact (v _ y J hJ _ _ _).trans (by rw [o]; exact C.face₃ _ _)
  · exact (w V k).trans ((GlobalTheory.NormalCubeExt.isCub_formal (G := G) (G3 G) k).s01 _ _ _)
  · exact (v' y J).trans (((h (Over.mk (pullback.snd (G3 G).hom j)) y J hJ).s01 _ _ _).trans
      (v _ y J hJ _ _ _).symm)
  · exact (w V k).trans ((GlobalTheory.NormalCubeExt.isCub_formal (G := G) (G3 G) k).s12 _ _ _)
  · exact (v' y J).trans (((h (Over.mk (pullback.snd (G3 G).hom j)) y J hJ).s12 _ _ _).trans
      (v _ y J hJ _ _ _).symm)
  · refine (Fintype.prod_sum_type _).trans (Eq.trans ?_ (Fintype.prod_sum_type _).symm)
    exact (GlobalTheory.NormalCubeExt.isCub_formal (G := G) (G4 G) k).coc (x4 G 0) (x4 G 1) (x4 G 2) (x4 G 3)
  · have C := h (Over.mk (pullback.snd (G4 G).hom j)) y J hJ
    have m : ∀ a b : G4 G ⟶ G, ρ (G4 G) ≫ padd G a b = (ρ (G4 G) ≫ a) * (ρ (G4 G) ≫ b) := fun a b =>
      MonObj.comp_mul _ _ _
    refine ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (v _ y J hJ _ _ _) (v _ y J hJ _ _ _))).trans
      (Eq.trans ?_ ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (v _ y J hJ _ _ _) (v _ y J hJ _ _ _))).symm)
    rw [m, m]
    exact C.coc _ _ _ _
end GlobalTheory.DenseCubeExt
