-- Prove2me | solution 1 for GlobalTheory.CapFrame.frame_matrix_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:39:06.622867+00:00
-- url     : https://prove2.me/submissions/40762d00-9371-487e-acff-c9c7497a2e1c

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_75.hex_03.Thm_GlobalTheory_CapFrame_dualIx_val
import Theorems.hex_1d.hex_04.Thm_GlobalTheory_CapFrame_herm_single
import Theorems.hex_10.hex_31.Thm_GlobalTheory_CapFrame_herm_smul_right
import Theorems.hex_50.hex_a5.Thm_GlobalTheory_CapFrame_isUnit_U
import Theorems.hex_ea.hex_a0.Thm_GlobalTheory_CapFrame_herm_U
import Theorems.hex_39.hex_1a.Thm_P2M_GlobalTheory_CapFrame_herm_U__61de0c83c4ce
import Theorems.hex_0a.hex_0a.Thm_P2M_GlobalTheory_CapFrame_herm_U___06eac80698b8
import Theorems.hex_ab.hex_31.Thm_GlobalTheory_CapFrame_conj_single_apply
import Theorems.hex_b4.hex_7b.Thm_GlobalTheory_CapFrame_frame_U
import Theorems.hex_87.hex_a9.Thm_GlobalTheory_CapFrame_frame_inv_fix
import Theorems.hex_46.hex_fe.Thm_GlobalTheory_CapFrame_frame_inv_mulVec_negativeVector
import Theorems.hex_60.hex_b5.Thm_GlobalTheory_CapFrame_frame_row
import Theorems.hex_52.hex_04.Thm_GlobalTheory_CapFrame_frame_support
import Theorems.hex_f2.hex_fb.Thm_GlobalTheory_CapFrame_norm_ell_sub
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
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace GlobalTheory.CapFrame
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (g : Mx k r), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → PI.UpqRep.IsFrameW k r z g → IsUnit g ∧ (∀ a b : Fin (2 * r + k + 1), a < b → ¬ (r ≤ a.val ∧ b.val ≤ r + k) → (∀ i j : Fin (2 * r + k + 1), ¬ (i < j ∧ ¬ (r ≤ i.val ∧ j.val ≤ r + k)) → (g * Matrix.single a b (1 : ℂ) * g⁻¹) i j = 0) ∧ ‖Formalism.QuantumDeterminants.ell k r z (g * Matrix.single a b 1 * g⁻¹) - star (Formalism.QuantumDeterminants.ell k r z (-((Formalism.QuantumDeterminants.Hpk k r) * (g * Matrix.single a b (1 : ℂ) * g⁻¹)ᴴ * (Formalism.QuantumDeterminants.Hpk k r))))‖ = (if b.val = a.val + 1 ∧ (b.val < r ∨ r + k < a.val) then (1 : ℝ) else if (a.val + 1 = r ∧ b.val = r + k) ∨ (a.val = r + k ∧ b.val = r + k + 1) then Real.sqrt (Formalism.QuantumDeterminants.Tz k r z) else 0)) ∧ (Formalism.FourierDecayAlt.Q.IsFrameOf k r [z] (fun i : Fin k => g *ᵥ Pi.single ((fun i : Fin k => (⟨r + i.val, by omega⟩ : Fin (2 * r + k + 1))) i) 1) ∧ ∀ i j : Fin k, Formalism.FourierDecayAlt.Q.unitB (Formalism.QuantumDeterminants.Hpk k r) (fun i : Fin k => g *ᵥ Pi.single ((fun i : Fin k => (⟨r + i.val, by omega⟩ : Fin (2 * r + k + 1))) i) 1) i j = g * Matrix.single ((fun i : Fin k => (⟨r + i.val, by omega⟩ : Fin (2 * r + k + 1))) i) ((fun i : Fin k => (⟨r + i.val, by omega⟩ : Fin (2 * r + k + 1))) j) 1 * g⁻¹) ∧ g⁻¹ *ᵥ Formalism.QuantumDeterminants.fvec k r z 0 = (if r = 0 then ((Real.sqrt (Formalism.QuantumDeterminants.Tz k r z) : ℝ) : ℂ) • Pi.single (Fin.last (2 * r + k)) 1 else Pi.single 0 1) ∧ gᵀ *ᵥ (flat k r (Formalism.QuantumDeterminants.fvec k r z 0)) = (if r = 0 then -((Real.sqrt (Formalism.QuantumDeterminants.Tz k r z) : ℝ) : ℂ) else 1) • Pi.single (Fin.last (2 * r + k)) 1 := by
  intro k r z g _ _ hg
  have hU := frame_U hg
  refine ⟨isUnit_U hU, fun a b hab h => ⟨frame_support hg a b hab h, norm_ell_sub hg a b⟩,
    ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro a i hi
    have := a.isLt
    have : g i ⟨r + a.val, by omega⟩ = 0 := by
      rw [frame_row hg hi, if_neg]
      simp only [Fin.ext_iff]; omega
    simpa using this
  · intro a b
    have := a.isLt
    have := b.isLt
    rw [herm_U hU, herm_single, Pi.single_apply]
    unfold sgnIx
    simp only [Fin.ext_iff, dualIx_val]
    split_ifs <;> first | omega | simp
  · intro a v hv
    have := a.isLt
    rw [List.mem_singleton.mp hv, herm_U'' hU, frame_inv_mulVec_negativeVector hg, herm_smul_right, herm_single,
      Pi.single_apply, if_neg, mul_zero, mul_zero]
    simp only [Fin.ext_iff, dualIx_val]
    split_ifs <;> omega
  · intro i j
    have := i.isLt
    have := j.isLt
    ext p q
    rw [conj_single_apply]
    unfold Formalism.FourierDecayAlt.Q.unitB
    rw [Matrix.of_apply, herm_U' hU, herm_single]
    have e1 : dualIx k r ⟨r + j.val, by omega⟩ = ⟨r + j.val, by omega⟩ := by
      unfold dualIx; rw [if_neg]; simp only; omega
    have e2 : sgnIx k r ⟨r + j.val, by omega⟩ = 1 := by
      unfold sgnIx; rw [if_neg]; simp only; omega
    rw [e1, e2]
    simp [bvec]
  · unfold fvec
    by_cases h : r = 0
    · rw [if_pos h, dif_neg (by simp [h]), frame_inv_mulVec_negativeVector hg]
      subst h
      congr 2
    · have h0 : (0 : Fin (r + 1)).val < r := by simp; omega
      rw [if_neg h, dif_pos h0]
      exact frame_inv_fix hg (j := 0) (Or.inl (by simp; omega))
  · funext d
    have hd := d.isLt
    have e : (gᵀ *ᵥ flat k r (fvec k r z 0)) d =
        herm (Hpk k r) (g *ᵥ Pi.single d 1) (fvec k r z 0) := by
      unfold flat herm
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e, herm_U'' hU]
    unfold fvec
    by_cases h : r = 0
    · rw [if_pos h, dif_neg (by simp [h]), frame_inv_mulVec_negativeVector hg, herm_smul_right, herm_single]
      unfold sgnIx
      simp only [Pi.smul_apply, Pi.single_apply, Fin.ext_iff, dualIx_val, Fin.val_last]
      split_ifs <;> first | omega | simp
    · have h0 : (0 : Fin (r + 1)).val < r := by simp; omega
      rw [if_neg h, dif_pos h0]
      have := frame_inv_fix hg (j := 0) (Or.inl (by simp; omega))
      have e0 : bvec (eI k r ⟨(0 : Fin (r + 1)).val, h0⟩) = Pi.single (0 : Fin (2 * r + k + 1)) (1 : ℂ) := rfl
      rw [e0, this, herm_single]
      unfold sgnIx
      simp only [Pi.smul_apply, Pi.single_apply, Fin.ext_iff, dualIx_val, Fin.val_last, Fin.val_zero]
      have hr : 0 < r := Nat.pos_of_ne_zero h
      have hr' : ¬ 0 = r + k := by omega
      simp [hr, hr', eq_comm]
end GlobalTheory.CapFrame
