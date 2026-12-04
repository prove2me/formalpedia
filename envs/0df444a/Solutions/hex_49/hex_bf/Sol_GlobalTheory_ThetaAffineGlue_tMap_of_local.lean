-- Prove2me | solution 1 for GlobalTheory.ThetaAffineGlue.tMap_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:40:46.698609+00:00
-- url     : https://prove2.me/submissions/60d17662-e4b0-45d8-9b9d-82c86a9d759a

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
import Theorems.hex_25.hex_e6.Thm_GlobalTheory_ThetaAffineGlue_lbIso_pull
import Theorems.hex_91.hex_55.Thm_GlobalTheory_ThetaAffineGlue_lbIso_cancel
import Theorems.hex_c8.hex_0c.Thm_GlobalTheory_ThetaAffineGlue_lbIso_of_local
import Theorems.hex_7e.hex_c5.Thm_GlobalTheory_ThetaAffineGlue_covers_of_isPullback
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_ThetaAffineGlue_hom_ext_of_charts
import Theorems.hex_5e.hex_e8.Thm_GlobalTheory_ThetaAffineGlue_exists_hom_of_charts
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_ThetaAffineGlue_isGrpPullback_of_charts
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_56.hex_6d.Thm_GlobalTheory_ThetaAffineGlue_IsMap_cancel
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_c1.hex_ea.Thm_GlobalTheory_EffCartierData_lbIso_pull
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_PolBaseChange_rigidified_pull
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_ThetaCocycle_PullsBack_cancel
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_89.hex_d6.Thm_GlobalTheory_ZM_TMap_cancel
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_tObj_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
variable (h₁ : Out.Laws) (h₂ : Out.Laws2) {g N' m : ℕ} {b : TBase o (N' ^ 2)} (hm : 2 ≤ m) (hd : m ^ 2 ∣ N')
  (hN : Odd N')
include h₁ h₂ hm hd hN
namespace GlobalTheory.ThetaAffineGlue
theorem _root_.solution [IsReduced S'] (u : TObj g (N' ^ 2) J b s') (t : TObj g (N' ^ 2) J b s) (f : S' ⟶ S)
    (h : ∀ p : S', ∃ (V : Scheme.{0}) (a : V ⟶ S') (r : V ⟶ Sp o) (v : TObj g (N' ^ 2) J b r),
      IsOpenImmersion a ∧ p ∈ Set.range a ∧ TMap v u a ∧ TMap v t (a ≫ f)) : TMap u t f := by
  choose V a r v ha hp hu ht using h
  choose χ hχ using hu
  choose ψ hψ using ht
  have ho : ∀ p, IsOpenImmersion (χ p) := fun p => MorphismProperty.of_isPullback (hχ p).1.1.flip (ha p)
  have hc' : ∀ y, ∃ p z, a p z = y := fun p => ⟨p, hp p⟩
  have hc := covers_of_isPullback hc' fun p => (hχ p).1.1
  obtain ⟨φ, hφ⟩ := exists_hom_of_charts χ ho hc ψ fun p q => by
    obtain ⟨w, ρ, hρ⟩ := GlobalTheory.tObj_pull o g _ J b _ _ _ _ (pullback.fst (a p) (a q)) (v p) rfl
    have k := IsMap.comp hρ (hχ p)
    rw [pullback.condition] at k
    obtain ⟨ρ', e, hρ'⟩ := IsMap.cancel k (hχ q)
    have k₁ := IsMap.comp hρ (hψ p)
    have k₂ := IsMap.comp hρ' (hψ q)
    rw [← pullback.condition_assoc] at k₂
    have : IsReduced (pullback (a p) (a q)) := isReduced_of_isOpenImmersion (pullback.fst (a p) (a q) ≫ a p)
    have E := unique h₁ h₂ hm hd hN w t k₁.1 k₂.1 k₁.2.1 k₂.2.1 fun i => (k₁.2.2.1 i).trans (k₂.2.2.1 i).symm
    let l : pullback (χ p) (χ q) ⟶ w.A.left := hρ.1.1.lift (pullback.fst _ _)
      (pullback.lift (pullback.fst _ _ ≫ (v p).A.hom) (pullback.snd _ _ ≫ (v q).A.hom) (by
        rw [Category.assoc, Category.assoc, ← (hχ p).1.1.w, ← (hχ q).1.1.w, pullback.condition_assoc]))
      (pullback.lift_fst _ _ _).symm
    have l₁ : l ≫ ρ = pullback.fst _ _ := hρ.1.1.lift_fst _ _ _
    have l₂ : l ≫ ρ' = pullback.snd _ _ := by
      rw [← cancel_mono (χ q), Category.assoc, e, ← Category.assoc, l₁, pullback.condition]
    rw [← l₁, ← l₂, Category.assoc, Category.assoc, E]
  have gp : IsGrpPullback u.A t.A f φ :=
    isGrpPullback_of_charts ha hc' (fun p => (hχ p).1) fun p => (hψ p).1.congr rfl (hφ p).symm
  refine ⟨φ, gp, ?_, fun i => ?_, fun j => ?_⟩
  · refine lbIso_of_local h₁.globalFns u.A u.ab u.isLB (pull_isLB t.isLB _) u.rigid
      (GlobalTheory.PolBaseChange.rigidified_pull gp t.rigid) fun p => ⟨(a p).opensRange, hp p, ?_⟩
    have hr : Set.range ((u.A.hom ⁻¹ᵁ (a p).opensRange).ι ≫ u.A.hom) ⊆ Set.range (a p) := by
      rintro _ ⟨z, rfl⟩
      exact z.2
    obtain ⟨j, hj⟩ : ∃ j, j ≫ χ p = (u.A.hom ⁻¹ᵁ (a p).opensRange).ι :=
      ⟨(hχ p).1.1.lift _ _ (IsOpenImmersion.lift_fac (a p) _ hr).symm, (hχ p).1.1.lift_fst _ _ _⟩
    have c : LBIso (v p).L ((t.L.pull φ).pull (χ p)) := lbIso_cancel (v p).isLB (pull_isLB t.isLB _) t.isLB
      (by rw [hφ]; exact (hψ p).2.1) (GlobalTheory.PolBaseChange.lbIso_refl (pull_isLB t.isLB _))
    rw [← hj]
    exact (lbIso_pull (hχ p).2.1 j).symm.trans (pull_isLB u.isLB _) (pull_isLB (v p).isLB _)
      (pull_isLB (pull_isLB t.isLB _) _) (lbIso_pull c j)
  · refine hom_ext_of_charts a ha hc' fun p => ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) ((hχ p).2.2.1 i).symm)).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (((v p).pt i).left ≫ ·) (hφ p))).trans ?_
    exact ((hψ p).2.2.1 i).trans (Category.assoc _ _ _)
  · refine hom_ext_of_charts χ ho hc fun p => ?_
    rw [← Category.assoc, ← (hχ p).2.2.2 j, Category.assoc, hφ, (hψ p).2.2.2 j, ← Category.assoc, hφ]
end GlobalTheory.ThetaAffineGlue
