-- Prove2me | solution 1 for GlobalTheory.TorsionLift.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:34:24.471251+00:00
-- url     : https://prove2.me/submissions/5026c0c0-a58d-448e-a7ad-03b94b2811bc

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_7c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionGeometricPointOfField
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_42.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinsetPointExtendsValuationSubalgebra
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageEqOneIffTorusPoint
import Definitions.hex_b1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageOneMulInv
import Definitions.hex_51.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLiftExtending
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormalTorusPointsSemiAbelianModel
import Definitions.hex_c3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionLiftAbelianPartFiniteExtension
import Theorems.hex_12.hex_da.Thm_GlobalTheory_TorsionLift_exists_big
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_24.hex_86.Thm_GlobalTheory_TorsionLift_correct
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_AbelianPartLift_main
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9e.hex_09.Thm_GlobalTheory_UU_image_eq_one_iff_torus_point
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ed.hex_f9.Thm_GlobalTheory_exists_complete_dvr_finite_subalgebra
import Theorems.hex_89.hex_b7.Thm_GlobalTheory_exists_finset_points_extend_valuationSubalgebra
import Theorems.hex_c3.hex_35.Thm_GlobalTheory_over_points_ext_of_injective
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionLift
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] {s : HidaSetting V A G}
namespace GlobalTheory.TorsionLift
theorem _root_.solution (t : Tower s) (a : t.Alg) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing V) F]
    [Algebra.IsAlgebraic (FractionRing V) F] [Algebra V F] [IsScalarTower V (FractionRing V) F] (N : ℕ) (hN : 1 ≤ N)
    (hfin : Finite {x : TF (R := V) F ⟶ a.B // x ^ N = 1}) :
    ∃ (W : Subalgebra V F) (_ : IsLocalRing W),
      IsAdicComplete ((IsLocalRing.maximalIdeal V).map (algebraMap V W)) W ∧ IsLocalHom (algebraMap V W) ∧
      (∀ z : F, z ^ N = 1 → z ∈ W) ∧ ∀ x : TF (R := V) F ⟶ a.B, x ^ N = 1 →
        ∃ (y : PT V W ⟶ G) (b : PT V W ⟶ a.B), y ^ N = 1 ∧ Im t a W y b ∧
          Spec.map (CommRingCat.ofHom W.val.toRingHom) ≫ b.left = x.left := by
  obtain ⟨h1, h2, h3⟩ := s.cdvr
  have hfs : FaithfulSMul V F := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq V (FractionRing V) F]
    exact (algebraMap (FractionRing V) F).injective.comp (IsFractionRing.injective V _)
  have halg : Algebra.IsAlgebraic V F := (IsFractionRing.comap_isAlgebraic_iff (A := V) (K := FractionRing V)).2 inferInstance
  have hp := a.isAb.proper
  have hTF : (TF (R := V) F).hom = Spec.map (CommRingCat.ofHom (algebraMap V F)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  obtain ⟨T, hT⟩ := GlobalTheory.exists_finset_points_extend_valuationSubalgebra V F a.B
    (Set.range fun x : {x : TF (R := V) F ⟶ a.B // x ^ N = 1} => x.1.left) (Set.finite_range _)
    (by rintro _ ⟨x, rfl⟩; exact (Over.w x.1).trans hTF)
  obtain ⟨W₁, hW₁, -, hc₁, hf₁, -, hl₁, hfr, -⟩ := GlobalTheory.exists_complete_dvr_finite_subalgebra V F T
  have hb : ∀ x : {x : TF (R := V) F ⟶ a.B // x ^ N = 1}, ∃ b : PT V W₁ ⟶ a.B,
      Spec.map (CommRingCat.ofHom W₁.val.toRingHom) ≫ b.left = x.1.left := fun x => by
    obtain ⟨y, hy, hy'⟩ := hT W₁ inferInstance hfr _ ⟨x, rfl⟩
    exact ⟨Over.homMk y hy, hy'⟩
  choose b hb using hb
  let q : TF (R := V) F ⟶ PT V W₁ := Over.homMk (Spec.map (CommRingCat.ofHom W₁.val.toRingHom))
    ((Over.w (ptMap W₁.val)).trans hTF.symm)
  have hbN : ∀ x, b x ^ N = 1 := fun x => by
    have hq : q ≫ b x = x.1 := Over.OverMorphism.ext (hb x)
    refine GlobalTheory.over_points_ext_of_injective _ a.B W₁ F W₁.val.toRingHom Subtype.val_injective _ _ _ ?_
    have : q ≫ (b x ^ N) = q ≫ 1 := by rw [MonObj.comp_pow, MonObj.comp_one, hq, x.2]
    exact congrArg (·.left) this
  have hy : ∀ x, ∃ y : PT V W₁ ⟶ G, Im t a W₁ y (b x) := fun x =>
    GlobalTheory.AbelianPartLift.main V A G s t a W₁ hc₁ hl₁ (b x)
  choose y hy using hy
  have hc : ∀ x, ∃ c, Tp t W₁ (y x ^ N) c := fun x =>
    (GlobalTheory.UU.image_eq_one_iff_torus_point V A G s t a W₁ hc₁ hl₁ _).1 (by
      have := (hy x).pow N
      rw [hbN] at this
      exact this)
  choose c hc using hc
  obtain ⟨W, hW, hle, hcW, hlW, hz, hd⟩ := exists_big V F W₁ N hN c
  refine ⟨W, hW, hcW, hlW, hz, fun x hx => ?_⟩
  obtain ⟨d, hd⟩ := hd ⟨x, hx⟩
  have h5 := (hc ⟨x, hx⟩).pull (Subalgebra.inclusion hle)
  rw [← hd, MonObj.comp_pow] at h5
  obtain ⟨y', hy1, hy2⟩ := correct hcW hlW ((hy ⟨x, hx⟩).pull (Subalgebra.inclusion hle)) N d h5
  refine ⟨y', _, hy1, hy2, ?_⟩
  rw [← hb ⟨x, hx⟩]
  change Spec.map _ ≫ Spec.map _ ≫ _ = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl
end GlobalTheory.TorsionLift
