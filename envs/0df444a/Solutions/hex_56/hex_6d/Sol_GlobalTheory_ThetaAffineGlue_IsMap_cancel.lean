-- Prove2me | solution 1 for GlobalTheory.ThetaAffineGlue.IsMap.cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:43:01.951213+00:00
-- url     : https://prove2.me/submissions/49109117-218d-4804-942c-bca4e47faf95

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_21.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueOpenCoverStatement
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
import Theorems.hex_91.hex_55.Thm_GlobalTheory_ThetaAffineGlue_lbIso_cancel
import Theorems.hex_96.hex_d9.Thm_GlobalTheory_ThetaAffineGlue_pt_hom
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_ThetaCocycle_PullsBack_cancel
import Theorems.hex_89.hex_d6.Thm_GlobalTheory_ZM_TMap_cancel
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ThetaAffineGlue
variable {o : Type} [CommRing o] {J : Type} {S S' S'' : Scheme.{0}} {s : S ⟶ Sp o} {s' : S' ⟶ Sp o}
  {s'' : S'' ⟶ Sp o}
variable {g k : ℕ} {b : TBase o k}
variable {t : TObj g k J b s} {t' : TObj g k J b s'} {t'' : TObj g k J b s''}
namespace GlobalTheory.ThetaAffineGlue
namespace IsMap
theorem _root_.solution {f : S' ⟶ S} {f' : S'' ⟶ S'} {φ : t'.A.left ⟶ t.A.left} {ρ : t''.A.left ⟶ t.A.left}
    (h' : IsMap t'' t (f' ≫ f) ρ) (h : IsMap t' t f φ) : ∃ χ, χ ≫ φ = ρ ∧ IsMap t'' t' f' χ := by
  have hp := h.1.1
  obtain ⟨χ, e, w⟩ : ∃ χ : t''.A.left ⟶ t'.A.left, χ ≫ φ = ρ ∧ χ ≫ t'.A.hom = t''.A.hom ≫ f' :=
    ⟨hp.lift ρ (t''.A.hom ≫ f') (by rw [h'.1.1.w, Category.assoc]), hp.lift_fst _ _ _, hp.lift_snd _ _ _⟩
  subst e
  refine ⟨χ, rfl, h.1.cancel h'.1 w, lbIso_cancel t''.isLB t'.isLB t.isLB h'.2.1 h.2.1, fun i => ?_, fun j => ?_⟩
  · apply hp.hom_ext
    · exact ((Category.assoc _ _ _).trans (h'.2.2.1 i)).trans ((Category.assoc _ _ _).trans
        ((congrArg (f' ≫ ·) (h.2.2.1 i).symm).trans (Category.assoc _ _ _).symm))
    · rw [Category.assoc, w, ← Category.assoc, pt_hom]
      exact (Category.id_comp _).trans (((Category.assoc _ _ _).trans
        (congrArg (f' ≫ ·) (pt_hom t' i))).trans (Category.comp_id _)).symm
  · apply hp.hom_ext
    · rw [Category.assoc, h'.2.2.2 j, Category.assoc, Category.assoc, h.2.2.2 j]
    · rw [Category.assoc, w, ← Category.assoc, Over.w, Category.assoc, Over.w, w]
end IsMap
end GlobalTheory.ThetaAffineGlue
