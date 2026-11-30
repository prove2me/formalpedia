-- Prove2me | solution 1 for GlobalTheory.Amp.CommonStab.nf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:48:12.140782+00:00
-- url     : https://prove2.me/submissions/e74bffd1-2e62-4cf3-a1a6-4dc5385ec494

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonalStatement
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_7e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismPropertiesStatement
import Definitions.hex_50.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructureStatement
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalForm
import Theorems.hex_e1.hex_13.Thm_GlobalTheory_Amp_CommonStab_mv
import Theorems.hex_b4.hex_d4.Thm_GlobalTheory_Amp_CommonStab_bv
import Theorems.hex_58.hex_f6.Thm_GlobalTheory_Amp_CommonStab_bv_ne
import Theorems.hex_ba.hex_1a.Thm_GlobalTheory_Amp_CommonStab_xst_coord
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.CommonStab
variable {k r j : ℕ}
namespace GlobalTheory.Amp.CommonStab
theorem _root_.solution {hj : j ≤ r} {β : Fin r → ℕ} {c : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {G : Mat k r}
    (h : IsNormal0 k r hj β c z z' G) :
    (∀ b : Fin r, b.val < j → ∃ a : Fin r, a.val < j ∧ G (esI k r b) (eI k r a) ≠ 0) ∧
    (∀ a : Fin r, a.val < j → ∃ b : Fin r, b.val < j ∧ G (esI k r b) (eI k r a) ≠ 0) ∧
    (∀ a b : Fin r, a.val < j → b.val < j → G (esI k r b) (eI k r a) ≠ 0 →
      β b = β a ∧ G *ᵥ bvec (eI k r a) = G (esI k r b) (eI k r a) • bvec (esI k r b)) ∧
    (∀ a b a' b' : Fin r, a.val < j → b.val < j → a'.val < j → b'.val < j → G (esI k r b) (eI k r a) ≠ 0 →
      G (esI k r b') (eI k r a') ≠ 0 → β b = β b' → b < b' → a' < a) := by
  obtain ⟨-, -, -, -, -, hX, -, -, hdet, hblk, hord⟩ := h
  have h3 : ∀ a b : Fin r, a.val < j → b.val < j → G (esI k r b) (eI k r a) ≠ 0 → β b = β a :=
    fun a b ha hb h => hblk ⟨b.val, hb⟩ ⟨a.val, ha⟩ h
  have h4 : ∀ a b a' b' : Fin r, a.val < j → b.val < j → a'.val < j → b'.val < j → G (esI k r b) (eI k r a) ≠ 0 →
      G (esI k r b') (eI k r a') ≠ 0 → β b = β b' → b < b' → a' < a :=
    fun a b a' b' ha hb ha' hb' h h' hβ hlt =>
      (hord ⟨b.val, hb⟩ ⟨a.val, ha⟩ ⟨b'.val, hb'⟩ ⟨a'.val, ha'⟩ h h' hβ).2.2 hlt
  refine ⟨fun b hb => ?_, fun a ha => ?_, fun a b ha hb h => ⟨h3 a b ha hb h, ?_⟩, h4⟩
  · by_contra hc
    push Not at hc
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero ⟨b.val, hb⟩ fun a => hc (Fin.castLE hj a) a.2)
  · by_contra hc
    push Not at hc
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero ⟨a.val, ha⟩ fun b => hc (Fin.castLE hj b) b.2)
  · funext i
    by_cases hi : i = esI k r b
    · subst hi; simp [mv, bv]
    · rw [Pi.smul_apply, bv_ne hi, smul_zero]
      by_cases hi' : ∀ b' : Fin r, b'.val < j → i ≠ esI k r b'
      · exact xst_coord (hX a ha).2 i hi'
      · push Not at hi'
        obtain ⟨b', hb', rfl⟩ := hi'
        rw [mv]
        by_contra hne
        have hβ : β b = β b' := (h3 a b ha hb h).trans (h3 a b' ha hb' hne).symm
        rcases lt_trichotomy b b' with hlt | heq | hlt
        · exact lt_irrefl _ (h4 a b a b' ha hb ha hb' h hne hβ hlt)
        · exact hi (by rw [heq])
        · exact lt_irrefl _ (h4 a b' a b ha hb' ha hb hne h hβ.symm hlt)
end GlobalTheory.Amp.CommonStab
