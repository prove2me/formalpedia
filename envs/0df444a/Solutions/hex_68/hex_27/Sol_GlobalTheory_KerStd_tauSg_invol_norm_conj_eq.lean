-- Prove2me | solution 1 for GlobalTheory.KerStd.tauSg_invol_norm_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:22:37.092136+00:00
-- url     : https://prove2.me/submissions/cc2d6030-42f5-4949-aa76-51ab5dd41aab

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_e5.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEq
import Theorems.hex_16.hex_51.Thm_GlobalTheory_KerStd_eTau_tauSg
import Theorems.hex_40.hex_b2.Thm_GlobalTheory_KerStd_sgm_mul_sgm
import Theorems.hex_a1.hex_e9.Thm_GlobalTheory_KerStd_sgm_ne_one
import Theorems.hex_11.hex_db.Thm_GlobalTheory_KerStd_sgm_mul_cc
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_02.Thm_Formalism_FrobeniusOrbits_galE_conjE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_85.hex_04.Thm_Formalism_HC_HostAx_galE_conjE
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fd.hex_6c.Thm_Formalism_MainNotions_GlobalTheoryTheory_jnt_inertiaD
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_InertCompare_coe_rhoH
import Theorems.hex_b9.hex_6b.Thm_GlobalTheory_InertCompare_emb_mul_galE
import Theorems.hex_6b.hex_d9.Thm_GlobalTheory_KerStd_SamePrime_norm_eq
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_natCast_mem_primeOf
import Theorems.hex_43.hex_f6.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_primeOf_isPrime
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.InertCompare GlobalTheory.Proof.IdempotentLatticeSequence
namespace GlobalTheory.KerStd
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), p = D.host.d →
    ∀ (τ : D.what₂.Tau), tauSg D (tauSg D τ) = τ ∧ tauSg D τ ≠ τ ∧
      ∀ y : D.host.E, ‖tauEmb D lam (tauSg D τ) (D.host.conj y)‖ = ‖tauEmb D lam τ y‖ := by
  intro D p _ lam hp τ
  subst hp
  refine ⟨?_, ?_, ?_⟩
  · apply D.eTau.injective
    apply Subtype.ext
    rw [eTau_tauSg, eTau_tauSg, mul_assoc, sgm_mul_sgm, mul_one]
  · intro h
    have h1 := congrArg (fun t => ((D.eTau t : D.R.Psi) : D.R.GG)) h
    simp only [eTau_tauSg] at h1
    exact sgm_ne_one D (mul_eq_left.mp h1)
  · intro y
    set g : D.R.GG := (D.eTau τ : D.R.GG) with hg
    let σ : D.host.E ≃ₐ[ℚ] D.host.E := D.host.sigmaOf ((1, -1), 1)
    have hgσ : D.host.galE σ = ((1, -1), 1) := by
      change D.host.galE
        ((D.host.gal).symm ((1, -1), 1)) = _
      exact D.host.gal.apply_symm_apply _
    have hemb : embT D (tauSg D τ) (D.host.conj y) = embT D τ (σ y) := by
      change D.host.emb _ (D.host.conj y) = D.host.emb g (σ y)
      rw [eTau_tauSg, ← hg]
      have e1 := emb_mul_galE D.host (g * sgm D) D.host.conj y
      have e2 := emb_mul_galE D.host g σ y
      have hc : D.host.galE D.host.conj = D.R.cc :=
        D.host.galE_conjE
      rw [hc] at e1
      rw [hgσ] at e2
      rw [← e1, ← e2, mul_assoc, sgm_mul_cc]
    have hsp : SamePrime (rhoH D lam τ) ((rhoH D lam τ).comp (σ : D.host.E →+* D.host.E)) := by
      intro a
      have hPp := primeOf_isPrime (rhoH D lam τ)
      have hd : (D.host.d : 𝓞 D.host.E) ∈ primeOf (rhoH D lam τ) := natCast_mem_primeOf _
      obtain ⟨z, hz, hze⟩ := (Formalism.MainNotions.GlobalTheoryTheory.jnt_inertiaD D _ hPp hd σ).2 (Or.inr hgσ) a
      have hz' : ‖rhoH D lam τ (σ (a : D.host.E)) - rhoH D lam τ (a : D.host.E)‖ < 1 := by
        rw [← map_sub, ← hze]
        exact hz
      change ‖rhoH D lam τ (a : D.host.E)‖ < 1 ↔ ‖rhoH D lam τ (σ (a : D.host.E))‖ < 1
      constructor
      · intro h
        rw [← sub_add_cancel (rhoH D lam τ (σ (a : D.host.E))) (rhoH D lam τ (a : D.host.E))]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hz' h)
      · intro h
        rw [← add_sub_cancel (rhoH D lam τ (σ (a : D.host.E))) (rhoH D lam τ (a : D.host.E))]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rw [norm_sub_rev]; exact hz'))
    have h1 := SamePrime.norm_eq hsp y
    have h2 : tauEmb D lam (tauSg D τ) (D.host.conj y) = tauEmb D lam τ (σ y) := by
      unfold tauEmb
      rw [hemb]
    rw [h2, ← coe_rhoH, h1]
    rfl
end GlobalTheory.KerStd
