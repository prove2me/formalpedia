-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.exists_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:38:41.230562+00:00
-- url     : https://prove2.me/submissions/b91156dc-a201-49bb-bcc0-629e1578f4e9

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution {j : ℕ} (hj : j ≤ r) (β : Fin r → ℕ) (Z : Matrix (Fin r) (Fin r) ℂ)
    (h : BlockAnti (fun a : Fin j => β (Fin.castLE hj a)) (Z.submatrix (Fin.castLE hj) (Fin.castLE hj))) :
    ∃ σ : Equiv.Perm (Fin r), (∀ a, (σ a).val < j ↔ a.val < j) ∧ (∀ a, β (σ a) = β a) ∧
      (∀ a : Fin r, a.val < j → Z a (σ a) ≠ 0 ∧ ∀ b : Fin r, b.val < j → b ≠ σ a → Z a b = 0) ∧
      ∀ a a' : Fin r, a.val < j → a'.val < j → β a = β a' → ‖Z a (σ a)‖ = ‖Z a' (σ a')‖ ∧ (a < a' → σ a' < σ a) := by
  obtain ⟨-, hdet, hblk, hrow⟩ := h
  have hex : ∀ a : Fin j, ∃ b : Fin j, Z (Fin.castLE hj a) (Fin.castLE hj b) ≠ 0 := by
    intro a
    by_contra hno
    push_neg at hno
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero a fun b => hno b)
  choose τ hτ using hex
  have hβτ : ∀ a, β (Fin.castLE hj a) = β (Fin.castLE hj (τ a)) := fun a => hblk a (τ a) (hτ a)
  have huniq : ∀ a b : Fin j, Z (Fin.castLE hj a) (Fin.castLE hj b) ≠ 0 → b = τ a := fun a b hb =>
    ((hrow a (τ a) a b (hτ a) hb rfl).2.1 rfl).symm
  have hτinj : Function.Injective τ := by
    intro a a' he
    by_contra hne
    have hb : β (Fin.castLE hj a) = β (Fin.castLE hj a') := by rw [hβτ a, hβτ a', he]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := (hrow a (τ a) a' (τ a') (hτ a) (hτ a') hb).2.2 hlt
      rw [he] at h1
      exact lt_irrefl _ h1
    · have h1 := (hrow a' (τ a') a (τ a) (hτ a') (hτ a) hb.symm).2.2 hlt
      rw [he] at h1
      exact lt_irrefl _ h1
  let f : Fin r → Fin r := fun a => if ha : a.val < j then Fin.castLE hj (τ ⟨a.val, ha⟩) else a
  have hf_c : ∀ a0 : Fin j, f (Fin.castLE hj a0) = Fin.castLE hj (τ a0) := fun a0 => dif_pos a0.isLt
  have hf_ge : ∀ a : Fin r, ¬ a.val < j → f a = a := fun a ha => dif_neg ha
  have hlift : ∀ a : Fin r, a.val < j → ∃ a0 : Fin j, Fin.castLE hj a0 = a := fun a ha =>
    ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
  have hfinj : Function.Injective f := by
    intro a a' he
    by_cases ha : a.val < j <;> by_cases ha' : a'.val < j
    · obtain ⟨a0, rfl⟩ := hlift a ha
      obtain ⟨a1, rfl⟩ := hlift a' ha'
      rw [hf_c, hf_c] at he
      rw [hτinj (Fin.castLE_injective hj he)]
    · obtain ⟨a0, rfl⟩ := hlift a ha
      rw [hf_c, hf_ge a' ha'] at he
      exact absurd (he ▸ (τ a0).isLt) ha'
    · obtain ⟨a1, rfl⟩ := hlift a' ha'
      rw [hf_c, hf_ge a ha] at he
      exact absurd (he.symm ▸ (τ a1).isLt) ha
    · rwa [hf_ge a ha, hf_ge a' ha'] at he
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_, ?_, ?_, ?_⟩
  · intro a
    simp only [Equiv.ofBijective_apply]
    by_cases ha : a.val < j
    · obtain ⟨a0, rfl⟩ := hlift a ha
      rw [hf_c]
      exact ⟨fun _ => ha, fun _ => (τ a0).isLt⟩
    · rw [hf_ge a ha]
  · intro a
    simp only [Equiv.ofBijective_apply]
    by_cases ha : a.val < j
    · obtain ⟨a0, rfl⟩ := hlift a ha
      rw [hf_c, hβτ a0]
    · rw [hf_ge a ha]
  · intro a ha
    simp only [Equiv.ofBijective_apply]
    obtain ⟨a0, rfl⟩ := hlift a ha
    rw [hf_c]
    refine ⟨hτ a0, fun b hb hne => ?_⟩
    obtain ⟨b0, rfl⟩ := hlift b hb
    by_contra hz
    exact hne (by rw [huniq a0 b0 hz])
  · intro a a' ha ha' hβ
    simp only [Equiv.ofBijective_apply]
    obtain ⟨a0, rfl⟩ := hlift a ha
    obtain ⟨a1, rfl⟩ := hlift a' ha'
    rw [hf_c, hf_c]
    obtain ⟨hn, -, hlt⟩ := hrow a0 (τ a0) a1 (τ a1) (hτ a0) (hτ a1) hβ
    refine ⟨hn, fun hlt' => ?_⟩
    have h2 := hlt (Fin.lt_def.mpr (Fin.lt_def.mp hlt'))
    exact Fin.lt_def.mpr (Fin.lt_def.mp h2)
end GlobalTheory.Amp.RConj
