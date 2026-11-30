-- Prove2me | solution 1 for GlobalTheory.PolExtend.exists_hom_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:45:59.270695+00:00
-- url     : https://prove2.me/submissions/05c831df-c8bd-4522-86a5-f52b711c93df

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_6a.hex_a9.Thm_GlobalTheory_PolExtend_eSec_fst
import Theorems.hex_98.hex_97.Thm_GlobalTheory_PolExtend_eSec_comp
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_ExtUnique_pullback_map_left_fst
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.PolExtend
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso GlobalTheory.GenericExtend TopologicalSpace
namespace GlobalTheory.PolExtend
theorem _root_.solution
    (hext : ∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K]
      [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'],
      IsSemiAbelian G → IsSemiAbelian G' →
      ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶
        (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f →
        ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f)
    {S U : Scheme.{0}} (j : U ⟶ S) [Mono j] {G G' : Over S} [GrpObj G] [GrpObj G'] (hG : IsSemiAbelian G)
    (hG' : IsSemiAbelian G') (φ : (Over.pullback j).obj G ⟶ (Over.pullback j).obj G') [IsMonHom φ]
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (l : Sp V ⟶ S)
    (κ : Sp (FractionRing V) ⟶ U) (hκ : κ ≫ j = jK V ≫ l) : ∃ F : pullback G.hom l ⟶ G'.left,
      (∀ ψ : pullback (pullback.snd G.hom l) (jK V) ⟶ pullback G.hom j,
        ψ ≫ pullback.fst G.hom j = pullback.fst _ _ ≫ pullback.fst G.hom l →
          ψ ≫ φ.left ≫ pullback.fst G'.hom j = pullback.fst _ _ ≫ F) ∧
      ∀ eV : Sp V ⟶ pullback G.hom l, eV ≫ pullback.fst G.hom l = l ≫ eSec G → eV ≫ pullback.snd G.hom l = 𝟙 _ →
        eV ≫ F = l ≫ eSec G' := by
  obtain ⟨α, hα, hα'⟩ := grpPullback_iso
    ((isGrpPullback_pullback ((Over.pullback l).obj G) (jK V)).comp (isGrpPullback_pullback G l))
    (((isGrpPullback_pullback ((Over.pullback j).obj G) κ).comp
      (isGrpPullback_pullback G j)).congr hκ rfl)
  obtain ⟨β, hβ, hβ'⟩ := grpPullback_iso
    (((isGrpPullback_pullback ((Over.pullback j).obj G') κ).comp
      (isGrpPullback_pullback G' j)).congr hκ rfl)
    ((isGrpPullback_pullback ((Over.pullback l).obj G') (jK V)).comp (isGrpPullback_pullback G' l))
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := hext V (FractionRing V) _ _ (IsSemiAbelian.pullback l G hG)
    (IsSemiAbelian.pullback l G' hG') (α.hom ≫ (Over.pullback κ).map φ ≫ β.hom) inferInstance
  refine ⟨F.left ≫ pullback.fst G'.hom l, fun ψ hψ => ?_, fun eV h₁ h₂ => ?_⟩
  · have h₁ := ExtUnique.pullback_map_left_fst (jK V) F
    have h₂ := ExtUnique.pullback_map_left_fst κ φ
    have h₃ : α.hom.left ≫ pullback.fst (pullback.snd G.hom j) κ = ψ := by
      rw [← cancel_mono (pullback.fst G.hom j), hψ]
      exact (Category.assoc _ _ _).trans hα'
    erw [hF'] at h₁
    rw [Over.comp_left, Over.comp_left] at h₁
    erw [← reassoc_of% h₁, hβ', reassoc_of% h₂, reassoc_of% h₃]
  · have : eV = eSec ((Over.pullback l).obj G) := by
      apply pullback.hom_ext
      · exact h₁.trans (eSec_fst l G).symm
      · exact h₂.trans (Over.w η[(Over.pullback l).obj G]).symm
    rw [this]
    erw [← Category.assoc, eSec_comp F]
    exact eSec_fst l G'
end GlobalTheory.PolExtend
