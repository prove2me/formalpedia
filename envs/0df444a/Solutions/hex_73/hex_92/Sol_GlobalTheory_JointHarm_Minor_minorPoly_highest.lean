-- Prove2me | solution 1 for GlobalTheory.JointHarm.Minor.minorPoly_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:50:51.061259+00:00
-- url     : https://prove2.me/submissions/f8ad2add-4cd6-42e3-9194-87a95ab060eb

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Theorems.hex_26.hex_09.Thm_GlobalTheory_JointHarm_Minor_lead_swap
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_6b.hex_82.Thm_GlobalTheory_JointHarm_Minor_lead_ne_zero
import Theorems.hex_0d.hex_9d.Thm_GlobalTheory_JointHarm_Minor_lead_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_bf.hex_b7.Thm_GlobalTheory_Capelli_rowOp_eq_colOp
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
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
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor
variable {σ : Type} {p r : ℕ}
namespace GlobalTheory.JointHarm.Minor
theorem _root_.solution : ∀ (σ : Type) [DecidableEq σ] (p r : ℕ) (z : Fin p × Fin r → σ),
    Function.Injective z → ∀ α : ℕ → ℕ, Antitone α → (∀ i, min p r ≤ i → α i = 0) →
    minorPoly z α ≠ 0 ∧ (∀ v ∈ (minorPoly z α).vars, v ∈ Set.range z) ∧
      BlockHW z α (minorPoly z α) := by
  intro σ _ p r z hz α hα h0
  have hp : ∀ i : Fin (min p r), i.val + 1 ≤ p := fun i => by
    have := i.isLt
    have := min_le_left p r
    omega
  have hr : ∀ i : Fin (min p r), i.val + 1 ≤ r := fun i => by
    have := i.isLt
    have := min_le_right p r
    omega
  have hP : minorPoly z α = ∏ i : Fin (min p r), lead z (hp i) (hr i) ^ (α i - α (i + 1)) := by
    unfold minorPoly
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold lead
    rfl
  have hcol : ∀ k l : Fin r, colOp ℂ z k l = rowOp ℂ (fun w : Fin r × Fin p => z w.swap) k l := by
    intro k l
    rw [GlobalTheory.Capelli.rowOp_eq_colOp]
    simp only [Prod.swap_swap]
  obtain ⟨hr1, hr2⟩ := what₂ z hz α hα (min p r) h0 hp hr
  obtain ⟨hc1, hc2⟩ := what₂ (fun w : Fin r × Fin p => z w.swap)
    (fun u v h => Prod.swap_injective (hz h)) α hα (min p r) h0 hr hp
  have hQ : ∏ i : Fin (min p r), lead (fun w : Fin r × Fin p => z w.swap) (hr i) (hp i) ^
      (α i - α (i + 1)) = minorPoly z α := by
    rw [hP]
    simp only [lead_swap]
  rw [hQ] at hc1 hc2
  rw [← hP] at hr1 hr2
  refine ⟨?_, ?_, ?_⟩
  · rw [hP]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (lead_ne_zero z hz (hp i) (hr i))
  · have hmem : minorPoly z α ∈ supported ℂ (Set.range z) := by
      rw [hP]
      exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (lead_mem z (hp i) (hr i)) _
    intro v hv
    exact (MvPolynomial.mem_supported.mp hmem) hv
  · unfold BlockHW
    exact ⟨hr1, fun k l hkl => by rw [hcol]; exact hc1 k l hkl, hr2,
      fun k => by rw [hcol]; exact hc2 k⟩
end GlobalTheory.JointHarm.Minor
