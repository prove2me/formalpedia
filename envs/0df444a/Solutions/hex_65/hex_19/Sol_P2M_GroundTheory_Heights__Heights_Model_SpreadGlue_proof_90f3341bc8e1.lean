-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_SpreadGlue_proof_90f3341bc8e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:46:17.977564+00:00
-- url     : https://prove2.me/submissions/a5364a90-2ffc-48dd-a297-4198eebda1f8

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
import Theorems.hex_24.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Model_isVectorBundle_of_two_36e4f4e69326
import Theorems.hex_15.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Model_restrictSpread_eq_5a288a64feeb
import Theorems.hex_89.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Model_res_spread_24b90255a68c
import Theorems.hex_e3.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Model_res_phi_c8e958a4cc71
import Theorems.hex_66.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Model_IsBasisOn_of_iso_15fe1f0a6e57
import Theorems.hex_0a.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_of_iso_efcac834adba
import Theorems.hex_2c.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b
import Theorems.hex_6b.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Model_mapIso_pullbackCompIso_refl_d1a5cb173cc5
import Theorems.hex_0c.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_comp__3ff0e312897d
import Theorems.hex_3b.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackIsoAlong_refl_4b91b8287c9c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_Model_pullbackIsoAlong_refl_4b91b8287c9c



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.Model
namespace SpreadGlue
theorem _root_.solution (hG : GlueTwo.Statement) (hI : IsoGlueTwo.Statement) :
    SpreadGlue.Statement := by
  intro X f R _ E W₁ W₂ E₁ E₂ hE₁ hE₂ α₁ α₂ V _ θ hθ
  have h₁ : W₁ ⊓ V ≤ (W₁ ⊔ W₂) ⊓ V := inf_le_inf_right V le_sup_left
  have h₂ : W₂ ⊓ V ≤ (W₁ ⊔ W₂) ⊓ V := inf_le_inf_right V le_sup_right
  have hO : (W₁ ⊔ W₂) ⊓ V ≤ W₁ ⊓ V ⊔ W₂ ⊓ V := inf_sup_right W₁ W₂ V ▸ le_rfl
  have k₁ : W₁ ⊓ W₂ ⊓ V ≤ W₁ ⊓ V := inf_le_inf_right V inf_le_left
  have k₂ : W₁ ⊓ W₂ ⊓ V ≤ W₂ ⊓ V := inf_le_inf_right V inf_le_right
  have hk : W₁ ⊓ V ⊓ (W₂ ⊓ V) ≤ W₁ ⊓ W₂ ⊓ V := fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  have l₁ : W₁ ⊓ V ≤ W₁ := inf_le_left
  have l₂ : W₂ ⊓ V ≤ W₂ := inf_le_left
  have m : W₁ ⊓ W₂ ⊓ V ≤ W₁ ⊓ W₂ := inf_le_left
  obtain ⟨F, e₁, e₂, he⟩ := hG X _ _ _ _ h₁ h₂ hO k₁ k₂ hk _ _
    ((pullbackCompIso (X.homOfLE_homOfLE k₁ l₁) (Iso.refl _)).symm ≪≫
      pullbackCompIso (X.homOfLE_homOfLE m (inf_le_left : W₁ ⊓ W₂ ≤ W₁)) (Iso.refl _) ≪≫ θ ≪≫
      (pullbackCompIso (X.homOfLE_homOfLE m (inf_le_right : W₁ ⊓ W₂ ≤ W₂)) (Iso.refl _)).symm ≪≫
      pullbackCompIso (X.homOfLE_homOfLE k₂ l₂) (Iso.refl _))
  have hF : IsVectorBundle F := isVectorBundle_of_two h₁ h₂ hO
    ((hE₁.pullback_of_isOpenImmersion _).of_iso e₁.symm)
    ((hE₂.pullback_of_isOpenImmersion _).of_iso e₂.symm)
  have hP₁ := (baseChangeMap f R).preimage_mono h₁
  have hP₂ := (baseChangeMap f R).preimage_mono h₂
  have hP : baseChangeMap f R ⁻¹ᵁ ((W₁ ⊔ W₂) ⊓ V) ≤ baseChangeMap f R ⁻¹ᵁ (W₁ ⊓ V) ⊔ baseChangeMap f R ⁻¹ᵁ (W₂ ⊓ V) := fun x hx => hO hx
  have kP₁ := (baseChangeMap f R).preimage_mono k₁
  have kP₂ := (baseChangeMap f R).preimage_mono k₂
  have hkP : baseChangeMap f R ⁻¹ᵁ (W₁ ⊓ V) ⊓ baseChangeMap f R ⁻¹ᵁ (W₂ ⊓ V) ≤ baseChangeMap f R ⁻¹ᵁ (W₁ ⊓ W₂ ⊓ V) := fun x hx => hk hx
  have sq1 := morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ V) ((W₁ ⊔ W₂) ⊓ V) h₁
  have sq2 := morphismRestrict_homOfLE (baseChangeMap f R) (W₂ ⊓ V) ((W₁ ⊔ W₂) ⊓ V) h₂
  have hι1 := (baseChange f R).homOfLE_ι hP₁
  have hι2 := (baseChange f R).homOfLE_ι hP₂
  refine ⟨F, hF, ⟨(hI (baseChange f R) _ _ _ _ hP₁ hP₂ hP kP₁ kP₂ hkP _ _
    ((pullbackCompIso (rfl : (baseChange f R).homOfLE hP₁ ≫ baseChangeMap f R ∣_ ((W₁ ⊔ W₂) ⊓ V) = _) (Iso.refl _)).symm ≪≫
      pullbackCompIso sq1 e₁ ≪≫ restrictSpread f R E l₁ α₁ ≪≫ pullbackCompIso hι1 (Iso.refl _))
    ((pullbackCompIso (rfl : (baseChange f R).homOfLE hP₂ ≫ baseChangeMap f R ∣_ ((W₁ ⊔ W₂) ⊓ V) = _) (Iso.refl _)).symm ≪≫
      pullbackCompIso sq2 e₂ ≪≫ restrictSpread f R E l₂ α₂ ≪≫ pullbackCompIso hι2 (Iso.refl _))
    ?_).choose⟩⟩

  have E1 : (baseChange f R).homOfLE kP₁ ≫ (baseChange f R).homOfLE hP₁ = (baseChange f R).homOfLE (kP₁.trans hP₁) :=
    (baseChange f R).homOfLE_homOfLE _ _
  have E2 : (baseChange f R).homOfLE kP₂ ≫ (baseChange f R).homOfLE hP₂ = (baseChange f R).homOfLE (kP₁.trans hP₁) :=
    (baseChange f R).homOfLE_homOfLE _ _
  have eg1 := (morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) (W₁ ⊓ V) k₁).symm
  have eg2 := (morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) (W₂ ⊓ V) k₂).symm
  have eι1 := (baseChange f R).homOfLE_ι kP₁
  have eι2 := (baseChange f R).homOfLE_ι kP₂
  have eιc := (baseChange f R).homOfLE_ι (kP₁.trans hP₁)
  have e'1 : (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V) ≫ X.homOfLE k₁) ≫ X.homOfLE h₁ = (baseChange f R).homOfLE (kP₁.trans hP₁) ≫ baseChangeMap f R ∣_ ((W₁ ⊔ W₂) ⊓ V) := by
    rw [← cancel_mono (Scheme.Opens.ι _)]; simp [morphismRestrict_ι]
  have e'2 : (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V) ≫ X.homOfLE k₂) ≫ X.homOfLE h₂ = (baseChange f R).homOfLE (kP₁.trans hP₁) ≫ baseChangeMap f R ∣_ ((W₁ ⊔ W₂) ⊓ V) := by
    rw [← cancel_mono (Scheme.Opens.ι _)]; simp [morphismRestrict_ι]
  have mRh1 := morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ V) W₁ l₁
  have mRh2 := morphismRestrict_homOfLE (baseChangeMap f R) (W₂ ⊓ V) W₂ l₂
  have hιQ1 := (baseChange f R).homOfLE_ι ((baseChangeMap f R).preimage_mono l₁)
  have hιQ2 := (baseChange f R).homOfLE_ι ((baseChangeMap f R).preimage_mono l₂)
  have es1 : (baseChange f R).homOfLE kP₁ ≫ (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono l₁) =
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₁.trans l₁)) := (baseChange f R).homOfLE_homOfLE _ _
  have es2 : (baseChange f R).homOfLE kP₂ ≫ (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono l₂) =
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₂.trans l₂)) := (baseChange f R).homOfLE_homOfLE _ _
  have A1 : (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V) ≫ X.homOfLE k₁) ≫ X.homOfLE l₁ =
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₁.trans l₁)) ≫ baseChangeMap f R ∣_ W₁ := by
    rw [← cancel_mono (Scheme.Opens.ι _)]; simp [morphismRestrict_ι]
  have A2 : (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V) ≫ X.homOfLE k₂) ≫ X.homOfLE l₂ =
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₂.trans l₂)) ≫ baseChangeMap f R ∣_ W₂ := by
    rw [← cancel_mono (Scheme.Opens.ι _)]; simp [morphismRestrict_ι]
  have B1 := (baseChange f R).homOfLE_ι ((baseChangeMap f R).preimage_mono (k₁.trans l₁))
  have B2 := (baseChange f R).homOfLE_ι ((baseChangeMap f R).preimage_mono (k₂.trans l₂))
  rw [res_phi E1 sq1 hι1 eg1 eι1 eιc e'1 e₁, res_phi E2 sq2 hι2 eg2 eι2 eιc e'2 e₂,
    restrictSpread_eq, restrictSpread_eq, res_spread _ mRh1 hιQ1 eg1 es1 eι1 A1 B1,
    res_spread _ mRh2 hιQ2 eg2 es2 eι2 A2 B2]

  have ekO := morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) ((W₁ ⊔ W₂) ⊓ V) (k₁.trans h₁)
  have c1 := pullbackCompIso_comp' (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V)) (X.homOfLE_homOfLE k₁ h₁) rfl ekO e'1 e₁
  have c2 := pullbackCompIso_comp' (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V)) (X.homOfLE_homOfLE k₂ h₂) rfl ekO e'2 e₂
  rw [c2, he, c1]

  have ek1 := morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) W₁ (k₁.trans l₁)
  have ek2 := morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) W₂ (k₂.trans l₂)
  have Am1 : (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V) ≫ X.homOfLE m) ≫ X.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) =
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₁.trans l₁)) ≫ baseChangeMap f R ∣_ W₁ := by
    rw [← cancel_mono (Scheme.Opens.ι _)]; simp [morphismRestrict_ι]
  have Am2 : (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V) ≫ X.homOfLE m) ≫ X.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) =
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₂.trans l₂)) ≫ baseChangeMap f R ∣_ W₂ := by
    rw [← cancel_mono (Scheme.Opens.ι _)]; simp [morphismRestrict_ι]
  have hk1' := mapIso_pullbackCompIso_refl (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V)) (X.homOfLE_homOfLE k₁ l₁) rfl ek1 A1 E₁
  have hk2' := mapIso_pullbackCompIso_refl (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V)) (X.homOfLE_homOfLE k₂ l₂) rfl ek2 A2 E₂
  have hm1' := mapIso_pullbackCompIso_refl (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V))
    (X.homOfLE_homOfLE m (inf_le_left : W₁ ⊓ W₂ ≤ W₁)) rfl ek1 Am1 E₁
  have hm2' := mapIso_pullbackCompIso_refl (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V))
    (X.homOfLE_homOfLE m (inf_le_right : W₁ ⊓ W₂ ≤ W₂)) rfl ek2 Am2 E₂
  have hθ' : (Scheme.Modules.pullback (baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V))).mapIso θ =
      (pullbackCompIso (rfl : baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V) ≫ X.homOfLE m = _) (Iso.refl _)).symm ≪≫
        pullbackIsoAlong (morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) (W₁ ⊓ W₂) m).symm
          (overlapIso f R E α₁ α₂) ≪≫
        pullbackCompIso (rfl : baseChangeMap f R ∣_ (W₁ ⊓ W₂ ⊓ V) ≫ X.homOfLE m = _) (Iso.refl _) := by
    rw [← hθ]
    simp only [pullbackIsoAlong, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id,
      Iso.trans_refl]

  have mRh'1 := morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂) W₁ inf_le_left
  have mRh'2 := morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂) W₂ inf_le_right
  have hιQ'1 := (baseChange f R).homOfLE_ι ((baseChangeMap f R).preimage_mono (inf_le_left : W₁ ⊓ W₂ ≤ W₁))
  have hιQ'2 := (baseChange f R).homOfLE_ι ((baseChangeMap f R).preimage_mono (inf_le_right : W₁ ⊓ W₂ ≤ W₂))
  have es'1 : (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono m) ≫
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (inf_le_left : W₁ ⊓ W₂ ≤ W₁)) =
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₁.trans l₁)) := (baseChange f R).homOfLE_homOfLE _ _
  have es'2 : (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono m) ≫
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (inf_le_right : W₁ ⊓ W₂ ≤ W₂)) =
      (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₂.trans l₂)) := (baseChange f R).homOfLE_homOfLE _ _
  have eιs := (baseChange f R).homOfLE_ι ((baseChangeMap f R).preimage_mono m)
  have r1 := res_spread _ mRh'1 hιQ'1 (morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) (W₁ ⊓ W₂) m).symm
    es'1 eιs Am1 B1 α₁
  have r2 := res_spread _ mRh'2 hιQ'2 (morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) (W₁ ⊓ W₂) m).symm
    es'2 eιs Am2 B2 α₂
  have hov : pullbackIsoAlong (morphismRestrict_homOfLE (baseChangeMap f R) (W₁ ⊓ W₂ ⊓ V) (W₁ ⊓ W₂) m).symm
      (overlapIso f R E α₁ α₂) =
      ((pullbackCompIso Am1 (Iso.refl _)).symm ≪≫
        pullbackCompIso (rfl : (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₁.trans l₁)) ≫ baseChangeMap f R ∣_ W₁ = _) α₁ ≪≫
        (pullbackCompIso B1 (Iso.refl _)).symm) ≪≫
      ((pullbackCompIso Am2 (Iso.refl _)).symm ≪≫
        pullbackCompIso (rfl : (baseChange f R).homOfLE ((baseChangeMap f R).preimage_mono (k₂.trans l₂)) ≫ baseChangeMap f R ∣_ W₂ = _) α₂ ≪≫
        (pullbackCompIso B2 (Iso.refl _)).symm).symm := by
    rw [← r1, ← r2, overlapIso, restrictSpread_eq, restrictSpread_eq]
    simp only [pullbackIsoAlong, Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm,
      Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm]
  rw [hk1', hm1', hθ', hov, hm2', hk2']
  simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.self_symm_id_assoc,
    Iso.symm_self_id_assoc, Iso.self_symm_id, Iso.trans_refl]
end SpreadGlue
end GroundTheory.Heights₂.Heights.Model
