-- Prove2me | solution 1 for GlobalTheory.KeyRoot.exists_common_countable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:39.104368+00:00
-- url     : https://prove2.me/submissions/b1ef088b-5344-4e1a-9f17-140a1ed4ffa7

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRingHomComplexCompEqOfCountable
import Definitions.hex_ed.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieBaseChange
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_16.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomDescendsToSubfieldContainingFinset
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_f5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBOfKeyViaField
import Definitions.hex_4e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCommonCountable
import Theorems.hex_34.hex_e2.Thm_GlobalTheory_KeyRoot_keyVia_cancel
import Theorems.hex_0c.hex_3d.Thm_GlobalTheory_KeyRoot_keyPB_iff
import Theorems.hex_cd.hex_a6.Thm_GlobalTheory_KeyRoot_exists_keyVia
import Theorems.hex_90.hex_bf.Thm_GlobalTheory_KeyRoot_exists_factor
import Theorems.hex_9e.hex_09.Thm_P2M_GlobalTheory_KeyRoot_spMap_comp__dd2a06338b55
import Theorems.hex_76.hex_07.Thm_GlobalTheory_GenSpread_lbIso_pull_pull
import Theorems.hex_b9.hex_a6.Thm_GlobalTheory_KeyDesc_keyPB_of_keyVia_field
import Theorems.hex_c4.hex_e9.Thm_GlobalTheory_hom_descends_to_subfield_containing_finset
import Theorems.hex_46.hex_25.Thm_GlobalTheory_isGrpPullback_of_fpqc
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_keyPB_trans
import Theorems.hex_a0.hex_fd.Thm_GlobalTheory_lbIso_descends_to_subfield_containing_finset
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyRoot
namespace GlobalTheory.KeyRoot
theorem _root_.solution {k K : Type} [Field k] [Countable k] [Field K] (σ : k →+* K) (y₀ y₁ : KeyIn k)
    (x : KeyIn K) (h₀ : KeyPB x y₀ σ) (h₁ : KeyPB x y₁ σ) :
    ∃ (k' : Subfield K) (α : k →+* k') (z : KeyIn k'), Countable k' ∧ KeyPB z y₀ α ∧ KeyPB z y₁ α := by
  obtain ⟨φ₀, w₀, V₀⟩ := (keyPB_iff _ _ _).1 h₀
  obtain ⟨φ₁, w₁, V₁⟩ := (keyPB_iff _ _ _).1 h₁
  have G₀ : IsGrpPullback x.P.A y₀.P.A (spMap σ) φ₀ := V₀.choose_spec.choose_spec.choose_spec.1
  have G₁ : IsGrpPullback x.P.A y₁.P.A (spMap σ) φ₁ := V₁.choose_spec.choose_spec.choose_spec.1
  have px := x.P.isAb.proper
  obtain ⟨s, hs⟩ := hom_descends_to_subfield_containing_finset k K σ x.P.A x.P.A y₀.P.A y₁.P.A φ₀ φ₁ G₀.1 G₁.1
    inferInstance inferInstance inferInstance (𝟙 _)
  obtain ⟨k₁, α₁, c₁, hs₁, rfl⟩ := exists_factor σ s s.countable_toSet
  obtain ⟨z₁, χ₁, u₁, U₁⟩ := exists_keyVia y₀ α₁
  obtain ⟨z₁', ω, u₁', U₁'⟩ := exists_keyVia y₁ α₁
  obtain ⟨φ', w', e', W'⟩ := keyVia_cancel U₁ V₀
  obtain ⟨ψ₁, w₁', e₁', W₁'⟩ := keyVia_cancel U₁' V₁
  have gU₁ : IsGrpPullback _ _ _ χ₁ := U₁.choose_spec.choose_spec.choose_spec.1
  have gU₁' : IsGrpPullback _ _ _ ω := U₁'.choose_spec.choose_spec.choose_spec.1
  have gW' : IsGrpPullback _ _ _ φ' := W'.choose_spec.choose_spec.choose_spec.1
  have gW₁' : IsGrpPullback _ _ _ ψ₁ := W₁'.choose_spec.choose_spec.choose_spec.1
  obtain ⟨f₁, hf₁⟩ := hs k₁ α₁ k₁.subtype rfl (fun a ha => ⟨⟨a, hs₁ ha⟩, rfl⟩) z₁.P.A z₁'.P.A φ' χ₁ ψ₁ ω gU₁.1 gU₁'.1
    e' e₁' gW'.1.w gW₁'.1.w
  have hψ : φ' ≫ f₁.left ≫ ω = φ₁ := by
    rw [← Category.assoc, hf₁, Over.id_left, Category.id_comp, e₁']
  have hψ' : (f₁.left ≫ ω) ≫ y₁.P.A.hom = z₁.P.A.hom ≫ spMap α₁ := by
    rw [Category.assoc, gU₁'.1.w, ← Category.assoc, Over.w]
  generalize f₁.left ≫ ω = ψ at hψ hψ'
  have pz := z₁.P.isAb.proper
  have lN := pull_isLB y₁.P.isLB ψ
  have iso₁ : LBIso (z₁.P.L.pull φ') ((y₁.P.L.pull ψ).pull φ') :=
    LBIso.trans (pull_isLB z₁.P.isLB _) x.P.isLB (pull_isLB lN _)
      (LBIso.symm ⟨w', W'.choose_spec.choose_spec.choose_spec.2.1⟩)
      (LBIso.trans x.P.isLB (pull_isLB y₁.P.isLB _) (pull_isLB lN _)
        ⟨w₁, V₁.choose_spec.choose_spec.choose_spec.2.1⟩ (GenSpread.lbIso_pull_pull y₁.P.isLB φ' hψ.symm))
  obtain ⟨s', hs'⟩ := lbIso_descends_to_subfield_containing_finset k₁ K k₁.subtype z₁.P.A x.P.A φ' z₁.P.L (y₁.P.L.pull ψ) gW'.1 inferInstance
    inferInstance z₁.P.isLB lN iso₁
  obtain ⟨k₂, α₂, c₂, hs₂, e₂⟩ := exists_factor k₁.subtype s' s'.countable_toSet
  obtain ⟨z₂, χ₂, u₂, U₂⟩ := exists_keyVia z₁ α₂
  have gU₂ : IsGrpPullback _ _ _ χ₂ := U₂.choose_spec.choose_spec.choose_spec.1
  have iso₂ := hs' k₂ α₂ k₂.subtype e₂ (fun a ha => ⟨⟨a, hs₂ ha⟩, rfl⟩) z₂.P.A χ₂ gU₂.1
  obtain ⟨φ'', w'', e'', W''⟩ := keyVia_cancel U₂ (e₂.symm ▸ W' : KeyVia x z₁ (k₂.subtype.comp α₂) φ' w')
  have gW'' : IsGrpPullback _ _ _ φ'' := W''.choose_spec.choose_spec.choose_spec.1
  have eσ : k₁.subtype.comp α₁ = k₂.subtype.comp (α₂.comp α₁) := by rw [← RingHom.comp_assoc, e₂]
  have eφ : φ₁ = φ'' ≫ χ₂ ≫ ψ := by rw [← Category.assoc, e'', hψ]
  subst eφ
  rw [eσ] at V₁ G₁
  have fl : Flat (spMap k₂.subtype) := inferInstance
  have su : Surjective (spMap k₂.subtype) := ⟨Function.surjective_to_subsingleton _⟩
  refine ⟨k₂, α₂.comp α₁, z₂, c₂, keyPB_trans _ _ _ _ _ _ _ _ ((keyPB_iff _ _ _).2 ⟨_, _, U₁⟩)
    ((keyPB_iff _ _ _).2 ⟨_, _, U₂⟩), GlobalTheory.KeyDesc.keyPB_of_keyVia_field k k₂ K _ _ y₁ z₂ x φ'' w'' (χ₂ ≫ ψ) w₁ W'' V₁ ?_ ?_⟩
  · refine isGrpPullback_of_fpqc _ _ _ _ _ _ _ _ φ'' _ fl su inferInstance gW'' (G₁.congr (spMap_comp' _ _) rfl) ?_
    rw [Category.assoc, hψ', ← Category.assoc, gU₂.1.w, Category.assoc, spMap_comp']
  · exact LBIso.trans z₂.P.isLB (pull_isLB z₁.P.isLB _) (pull_isLB y₁.P.isLB _)
      ⟨u₂, U₂.choose_spec.choose_spec.choose_spec.2.1⟩
      (LBIso.trans (pull_isLB z₁.P.isLB _) (pull_isLB lN _) (pull_isLB y₁.P.isLB _) iso₂
        (GenSpread.lbIso_pull_pull y₁.P.isLB χ₂ rfl).symm)
end GlobalTheory.KeyRoot
