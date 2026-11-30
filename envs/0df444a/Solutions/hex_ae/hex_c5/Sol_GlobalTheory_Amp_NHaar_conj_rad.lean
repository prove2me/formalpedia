-- Prove2me | solution 1 for GlobalTheory.Amp.NHaar.conj_rad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:46:37.308796+00:00
-- url     : https://prove2.me/submissions/26ba5210-8462-452b-9f63-1a6b0176951d

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Theorems.hex_bb.hex_08.Thm_GlobalTheory_Amp_NHaar_upper_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_d8.hex_a3.Thm_GlobalTheory_Amp_Rad_radical
import Theorems.hex_5c.hex_af.Thm_GlobalTheory_Amp_UEmb_uEmb_hom
import Theorems.hex_2e.hex_15.Thm_GlobalTheory_T_unipotent_levi_radical_coords_homeomorph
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
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NHaar
namespace GlobalTheory.Amp.NHaar
theorem _root_.solution (k r : ℕ) (q0 : PPar k r) (x : UT r → ℂ) :
    ∃ q1 : PPar k r, pOf k r q0 * uEmb k r (upper x) = uEmb k r (upper x) * pOf k r q1 := by
  obtain ⟨hbij, -, -⟩ := GlobalTheory.T.unipotent_levi_radical_coords_homeomorph k r
  obtain ⟨hmul, -, hact, hdet⟩ := GlobalTheory.Amp.UEmb.uEmb_hom k r
  obtain ⟨hp, hsk, -⟩ := GlobalTheory.Amp.Rad.radical k r
  obtain ⟨-, hNm, hNi⟩ := Formalism.QuantumDeterminants.nSubgroup k r
  have hu : IsUnit (upper x).det := by rw [(hdet x).1]; exact isUnit_one
  have hui : IsUnit (upper x)⁻¹.det := Matrix.isUnit_nonsing_inv_det _ hu
  have hp0 : pOf k r q0 ∈ Nset k r := ((hp _ _).2.2.2 (hsk _ _)).1
  have hinv : uEmb k r (upper x) * (uEmb k r (upper x))⁻¹ = 1 := by
    rw [(hact _ hu).2.1, ← hmul _ _ hu hui, Matrix.mul_nonsing_inv _ hu, (GlobalTheory.Amp.UEmb.uEmb_hom k r).2.1]
  have hinv' : (uEmb k r (upper x))⁻¹ * uEmb k r (upper x) = 1 := mul_eq_one_comm.1 hinv
  obtain ⟨⟨x1, q1⟩, -, h1⟩ := hbij.surjOn
    (hNm _ (hNi _ (hdet x).2) _ (hNm _ hp0 _ (hdet x).2))
  have h1' : uEmb k r (upper x1) * pOf k r q1 =
    (uEmb k r (upper x))⁻¹ * (pOf k r q0 * uEmb k r (upper x)) := h1
  have hu1 : IsUnit (upper x1).det := by rw [(hdet x1).1]; exact isUnit_one
  have hfix : ∀ (q : PPar k r) (b : Fin r), pOf k r q *ᵥ bvec (eI k r b) = bvec (eI k r b) :=
    fun q b => (hp _ _).1 b
  have hx1 : x1 = 0 := by
    funext p
    have h2 := congrArg (fun g => g *ᵥ bvec (eI k r p.1.2)) h1'
    have h3 : pOf k r q0 *ᵥ (uEmb k r (upper x) *ᵥ bvec (eI k r p.1.2)) =
        uEmb k r (upper x) *ᵥ bvec (eI k r p.1.2) := by
      rw [(hact _ hu).2.2.1, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hfix]
    simp only [← Matrix.mulVec_mulVec, hfix, h3] at h2
    rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec] at h2
    have h4 := congrFun h2 (eI k r p.1.1)
    have hne : eI k r p.1.1 ≠ eI k r p.1.2 := fun h => by
      have := congrArg Fin.val h
      exact p.2.ne (Fin.ext this)
    rw [bvec, Matrix.mulVec_single_one, Pi.single_eq_of_ne hne] at h4
    have h5 : uEmb k r (upper x1) (eI k r p.1.1) (eI k r p.1.2) = x1 p := by
      have : uEmb k r (upper x1) (eI k r p.1.1) (eI k r p.1.2) = upper x1 p.1.1 p.1.2 :=
        dif_pos (⟨p.1.1.2, p.1.2.2⟩ : (eI k r p.1.1).val < r ∧ (eI k r p.1.2).val < r)
      rw [this]; exact dif_pos p.2
    rw [← h5]; exact h4
  refine ⟨q1, ?_⟩
  rw [hx1, upper_zero, (GlobalTheory.Amp.UEmb.uEmb_hom k r).2.1, one_mul] at h1'
  rw [h1', ← Matrix.mul_assoc, hinv, one_mul]
end GlobalTheory.Amp.NHaar
