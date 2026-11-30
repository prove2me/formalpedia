-- Prove2me | solution 1 for PI.FRS.le_Xa_of_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:58:22.138853+00:00
-- url     : https://prove2.me/submissions/a33caa96-05a6-4b5b-8164-14f7705f134a

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
import Theorems.hex_60.hex_dc.Thm_PI_FRS_fvec_castSucc
import Theorems.hex_be.hex_35.Thm_PI_FRS_Xa_mono
import Theorems.hex_b5.hex_de.Thm_PI_FRS_e_mem_Xa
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
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (c : Fin (r + 1) → E)
    (hs : SameFlag F F' c) :
    ∀ a : ℕ, a ≤ r → F.Xa a ≤ F'.Xa a ∧ ∀ k : Fin r, k.val < a → c k.castSucc ≠ 0
  | 0, _ => by
    refine ⟨?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    have h0 : F.Xa 0 = ⊥ := by simp [FlagG.Xa]
    rw [h0]
    exact bot_le
  | a + 1, ha => by
    obtain ⟨ih1, ih2⟩ := solution F F' c hs a (by omega)
    obtain ⟨ka, hka⟩ : ∃ ka : Fin r, ka.val = a := ⟨⟨a, by omega⟩, rfl⟩
    have hsa := hs ka.castSucc
    rw [fvec_castSucc, fvec_castSucc, Fin.val_castSucc, hka] at hsa
    have hmem : F'.e ka - c ka.castSucc • F.e ka ∈ F'.Xa a := ih1 hsa
    have hc : c ka.castSucc ≠ 0 := by
      intro h0
      rw [h0, zero_smul, sub_zero] at hmem
      exact F'.e_indep.notMem_span_image (s := {i : Fin r | i.val < a}) (x := ka)
        (by simp [hka]) hmem
    refine ⟨?_, ?_⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      have hk' : k.val < a + 1 := hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
      · exact Xa_mono F' (Nat.le_succ a) (ih1 (e_mem_Xa F h))
      · have hkk : k = ka := Fin.ext (h.trans hka.symm)
        subst hkk
        have h1 : F'.e k ∈ F'.Xa (a + 1) := e_mem_Xa F' (by omega)
        have h2 := Xa_mono F' (Nat.le_succ a) hmem
        have h3 := Submodule.smul_mem _ (c k.castSucc)⁻¹ (sub_mem h1 h2)
        rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact ih2 k h
      · have hkk : k = ka := Fin.ext (h.trans hka.symm)
        rw [hkk]
        exact hc
end PI.FRS
