-- Prove2me | solution 1 for GlobalTheory.Degen.exists_form_correction_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:48:50.378398+00:00
-- url     : https://prove2.me/submissions/98f8ca7a-9cb5-4c78-b3c7-0eb5f31df5ff

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_17.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmpleStatement
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPull
import Definitions.hex_3e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubmoduleEqTopOfSupSmulOfIsNilpotent
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_38.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsVeryAmpleH1Zero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFormCorrectionOfVanishingAfterBaseChangeStatement
import Definitions.hex_94.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFormCorrectionNextThickeningLocal
import Theorems.hex_f3.hex_36.Thm_GlobalTheory_Degen_PolyStepLocal_nilpotent_ker
import Theorems.hex_bc.hex_d9.Thm_GlobalTheory_Degen_PolyStepLocal_exists_h1Zero_pw
import Theorems.hex_42.hex_0c.Thm_GlobalTheory_Degen_PolyStepLocal_exists_form_lift
import Theorems.hex_46.hex_66.Thm_GlobalTheory_Degen_PolyStepLocal_cst_comp_spec
import Theorems.hex_ad.hex_6d.Thm_GlobalTheory_Degen_PolyStepLocal_exists_pull_tower
import Theorems.hex_23.hex_c2.Thm_GlobalTheory_AbLaw_VeryAmplePull_veryAmpleBy_pull
import Theorems.hex_7b.hex_5e.Thm_GlobalTheory_AbLaw_veryAmpleBy_of_isNilpotent
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_3e.hex_a8.Thm_GlobalTheory_MorAlg_exists_isPull
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_T_exists_form_correction_of_vanishing_after_baseChange
import Theorems.hex_88.hex_35.Thm_GlobalTheory_T_serre_vanishing_very_ample
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_40.hex_38.Thm_GlobalTheory_Unif_PolyStep_nilpotent_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Degen.PolyStepLocal
namespace GlobalTheory.Degen
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R), I ≠ ⊤ → ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left), (∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) → (∀ e, Flat (Y e).hom) → ∀ (H : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (H e) ((H (e + 1)).pull (β e))), (∀ e, (H e).IsLB ∧ (v e).IsGen) → ∀ (n : ℕ) (s : ∀ e, Fin (n + 1) → LB.Sec (H e)), (∀ e j, (∀ z (k : (H (e + 1)).ι) (k' : (H e).ι), (β e) z ∈ (H (e + 1)).U k → z ∈ (H e).U k' → gs (β e) z _ ((s (e + 1) j).f k) = (Geo.Tor.gw (v e) (𝟙 _) z k k').val * gs (𝟙 _) z _ ((s e j).f k'))) → VeryAmpleBy (Y 0).hom (H 0) (s 0) → ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ (e : ℕ) (F : MvPolynomial (Fin (n + 1)) R), F.IsHomogeneous t → (∀ k : (H e).ι, MvPolynomial.eval₂Hom (cst ((Y (e)).hom ≫ thick R I (e)) ((H e).U k)) (fun j => (s e j).f k) (F) = 0) → ∃ G : MvPolynomial (Fin (n + 1)) R, G.IsHomogeneous t ∧ (∀ d, MvPolynomial.coeff d G ∈ I ^ (e + 1)) ∧ (∀ k : (H (e + 1)).ι, MvPolynomial.eval₂Hom (cst ((Y (e + 1)).hom ≫ thick R I (e + 1)) ((H (e + 1)).U k)) (fun j => (s (e + 1) j).f k) (F - G) = 0) := by
  intro R _ _ _ I hI Y β hβ hflat H v hH n s hs hva
  have hle : ∀ r ∈ I ^ (0 + 1), IsLocalRing.residue R r = 0 := fun r hr => by
    rw [zero_add, pow_one] at hr
    exact (IsLocalRing.residue_eq_zero_iff r).2 (IsLocalRing.le_maximalIdeal hI hr)
  let φ : R ⧸ I ^ (0 + 1) →+* IsLocalRing.ResidueField R := Ideal.Quotient.lift _ (IsLocalRing.residue R) hle
  have hφ : Function.Surjective φ := Ideal.Quotient.lift_surjective_of_surjective _ hle IsLocalRing.residue_surjective
  have hP := IsPullback.of_hasPullback (Y 0).hom (Spec.map (CommRingCat.ofHom φ))
  set π := pullback.fst (Y 0).hom (Spec.map (CommRingCat.ofHom φ))
  set f₀ := pullback.snd (Y 0).hom (Spec.map (CommRingCat.ofHom φ))
  have hL := LB.isLB_pull (hH 0).1 π
  obtain ⟨s₀, hs₀⟩ := GlobalTheory.MorAlg.exists_isPull π (hH 0).1 (s 0)
  have hva₀ : VeryAmpleBy f₀ ((H 0).pull π) s₀ := by
    obtain ⟨w, hw, c⟩ := hs₀
    refine GlobalTheory.AbLaw.VeryAmplePull.veryAmpleBy_pull _ _ (Y 0).hom (H 0) n (s 0) (hH 0).1 hva _ φ _ f₀ π hP.w ?_ _ w
      s₀ hL hw c
    have : pullback.lift π f₀ hP.w = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.id_comp]
      · rw [pullback.lift_snd, Category.id_comp]
    rw [this]
    infer_instance
  obtain ⟨t₁, ht₁⟩ := exists_h1Zero_pw _ _ f₀ _ n s₀ hL hva₀
  obtain ⟨t₂, ht₂⟩ := GlobalTheory.T.serre_vanishing_very_ample.2 _ _ f₀ _ n s₀ hL hva₀
  refine ⟨max t₁ t₂, fun t ht e F hF hF0 => ?_⟩
  obtain ⟨j₀, hj, w, hw', hr⟩ := exists_pull_tower _ Y β hβ H (fun e => (hH e).1) s
    (fun e => ⟨v e, (hH e).2, hs e⟩) e
  have hvae : VeryAmpleBy (Y (e + 1)).hom (H (e + 1)) (s (e + 1)) :=
    GlobalTheory.AbLaw.veryAmpleBy_of_isNilpotent _ _ _ (Ideal.Quotient.factor_surjective _) (nilpotent_ker I _) _ _ _ _ j₀ hj
      _ _ w n _ _ (hH _).1 (hH _).1 hw' hr hva
  obtain ⟨w₀, hw₀, c₀⟩ := GlobalTheory.MorAlg.IsPull.comp (hH (e + 1)).1 (hH 0).1 hL ⟨w, hw', hr⟩ hs₀
  have hP₀ := hP.paste_horiz hj
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hP₀
  have hne : I ^ (e + 1 + 1) ≠ ⊤ := fun h => hI (top_unique (h ▸ Ideal.pow_le_self (by omega)))
  have : Nontrivial (R ⧸ I ^ (e + 1 + 1)) := Ideal.Quotient.nontrivial_iff.2 hne
  have : IsLocalRing (R ⧸ I ^ (e + 1 + 1)) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have c₁ : β e ≫ (Y (e + 1)).hom ≫ thick R I (e + 1) = (Y e).hom ≫ thick R I e := by
    rw [← Category.assoc, (hβ e).w, Category.assoc, thickTrans_comp]
  obtain ⟨G₀, hG₀, hc, hz⟩ := GlobalTheory.T.exists_form_correction_of_vanishing_after_baseChange _ _ (Y (e + 1)).hom (hflat _) _ n _ (hH _).1 hvae _ _
    (hφ.comp (Ideal.Quotient.factor_surjective _)) _ _ _ hP₀ _ w₀ s₀ hL hw₀ c₀ t (ht₁ t (le_of_max_le_left ht))
    (ht₂ t (le_of_max_le_right ht)) _ _ _ (β e) (Y e).hom (hβ e) _ (v e) (s e) (hH e).1 (hH e).2 (hs e)
    (MvPolynomial.map (Ideal.Quotient.mk _) F) (hF.map _) (fun k => by
      rw [MvPolynomial.eval₂Hom_map_hom, ← cst_comp_spec, Category.assoc]
      exact (congrArg (fun p => MvPolynomial.eval₂Hom (GlobalTheory.AbLaw.cst p ((H e).U k)) (fun j => (s e j).f k) F) c₁).trans
        (hF0 k))
  obtain ⟨G, hG, rfl⟩ := exists_form_lift _ Ideal.Quotient.mk_surjective hG₀
  refine ⟨G, hG, fun d => ?_, fun k => ?_⟩
  · have h := hc d
    rw [MvPolynomial.coeff_map, Ideal.Quotient.factor_mk] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  · have h := hz k
    rw [← map_sub, MvPolynomial.eval₂Hom_map_hom, ← cst_comp_spec] at h
    exact h
end GlobalTheory.Degen
