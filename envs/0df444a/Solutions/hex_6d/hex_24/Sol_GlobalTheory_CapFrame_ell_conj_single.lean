-- Prove2me | solution 1 for GlobalTheory.CapFrame.ell_conj_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:17:54.877837+00:00
-- url     : https://prove2.me/submissions/00bea790-042f-4fff-8d9c-c1532c3fcbdf

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_ab.hex_31.Thm_GlobalTheory_CapFrame_conj_single_apply
import Theorems.hex_46.hex_fe.Thm_GlobalTheory_CapFrame_frame_inv_mulVec_negativeVector
import Theorems.hex_b0.hex_ae.Thm_GlobalTheory_CapFrame_frame_inv_col
import Theorems.hex_60.hex_b5.Thm_GlobalTheory_CapFrame_frame_row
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
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace GlobalTheory.CapFrame
theorem _root_.solution (hg : PI.UpqRep.IsFrameW k r z g) (a b : Fin (2 * r + k + 1)) :
    ell k r z (g * Matrix.single a b (1 : ℂ) * g⁻¹) =
      if b.val = a.val + 1 ∧ b.val < r then 1
      else if a.val + 1 = r ∧ b.val = r + k then ((Real.sqrt (Tz k r z) : ℝ) : ℂ) else 0 := by
  have key : ∀ c : Fin r,
      (if h : c.val + 1 < r then (g * Matrix.single a b (1 : ℂ) * g⁻¹) (eI k r c) (eI k r ⟨c.val + 1, h⟩)
        else ((g * Matrix.single a b (1 : ℂ) * g⁻¹) *ᵥ z) (eI k r c)) =
      if c.val = a.val then (if b.val = a.val + 1 ∧ b.val < r then 1
        else if a.val + 1 = r ∧ b.val = r + k then ((Real.sqrt (Tz k r z) : ℝ) : ℂ) else 0) else 0 := by
    intro c
    have hc := c.isLt
    have hrow : g (eI k r c) a = if c.val = a.val then 1 else 0 := by
      rw [frame_row hg (Or.inl hc)]
      simp only [Fin.ext_iff, eI]
    by_cases h : c.val + 1 < r
    · rw [dif_pos h, conj_single_apply, hrow, frame_inv_col hg _ (Or.inl h)]
      simp only [Fin.ext_iff, eI]
      split_ifs <;> first | omega | simp
    · rw [dif_neg h, ← Matrix.mulVec_mulVec, frame_inv_mulVec_negativeVector hg, Matrix.mulVec_smul, Pi.smul_apply]
      have : ((g * Matrix.single a b (1 : ℂ)) *ᵥ
          Pi.single (⟨r + k, by omega⟩ : Fin (2 * r + k + 1)) (1 : ℂ)) (eI k r c) =
          g (eI k r c) a * if b.val = r + k then 1 else 0 := by
        have := conj_single_apply g 1 a b (eI k r c) ⟨r + k, by omega⟩
        rw [Matrix.mul_one, Matrix.one_apply] at this
        simp only [Fin.ext_iff] at this
        rw [← this]
        simp
      rw [this, hrow]
      split_ifs <;> first | omega | simp
  unfold ell
  rw [Finset.sum_congr rfl fun c _ => key c]
  by_cases ha : a.val < r
  · rw [Finset.sum_eq_single (⟨a.val, ha⟩ : Fin r)]
    · simp
    · intro c _ hc
      rw [if_neg fun e => hc (Fin.ext e)]
    · simp
  · rw [Finset.sum_eq_zero, if_neg (by omega), if_neg (by omega)]
    intro c _
    have := c.isLt
    rw [if_neg (by omega)]
end GlobalTheory.CapFrame
