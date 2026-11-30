-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.injOn_rootCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:11:31.824816+00:00
-- url     : https://prove2.me/submissions/8a206f5b-b814-4c29-90d6-901cf33b755d

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_c3.hex_68.Thm_GlobalTheory_SnMass_RootUniq_blockIdx_mono
import Theorems.hex_1a.hex_47.Thm_GlobalTheory_SnMass_RootUniq_ptMat_cancel
import Theorems.hex_4a.hex_e7.Thm_GlobalTheory_SnMass_RootUniq_mem_rootPat
import Theorems.hex_ca.hex_31.Thm_GlobalTheory_SnMass_RootUniq_zhatO_eq
import Theorems.hex_85.hex_e4.Thm_GlobalTheory_SnMass_RootUniq_zhat_move
import Theorems.hex_93.hex_0d.Thm_GlobalTheory_SnMass_RootUniq_pt_move
import Theorems.hex_fc.hex_76.Thm_GlobalTheory_SnMass_RootUniq_eq_one_of_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_56.hex_2d.Thm_Formalism_QuantumDeterminants_N_F
import Theorems.hex_a2.hex_a8.Thm_Formalism_QuantumDeterminants_Uof_diag
import Theorems.hex_dc.hex_24.Thm_Formalism_QuantumDeterminants_Uof_lower_zero
import Theorems.hex_d8.hex_5d.Thm_Formalism_QuantumDeterminants_Zhat_eq
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_13.hex_4d.Thm_GlobalTheory_Amp_RootMove_unit_det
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
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {g : Mat k r}
    (hg : g ∈ GG k r) (hG : Gf k r z z' g ≠ 0) {p : Point ℂ (r + 1)} (hp : ZhatO k r z z' g = ptMat p) :
    Set.InjOn (rootCoords k r z' p) {x : Mt k r | Matrix.of x ∈ Rset k r g} := by
  have N := nSubgroup k r
  have hu := unit_det hg
  have blk : ∀ x ∈ Rset k r g, ∀ c d : Fin (r + 1), blockIdx p.1 c.val < blockIdx p.1 d.val → Uof k r z' x c d = 0 := by
    intro x hx
    refine (pt_move hz hz' (N.2.2 _ hx.2) hx.1 hp (p' := p) ?_).2
    have : (g * x * g⁻¹)⁻¹ * g * x = g := by
      simp only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.nonsing_inv_mul _ (unit_det hx.1.1), Matrix.mul_one]
    rw [this, hp]
  intro x hx y hy hxy
  change Matrix.of x ∈ Rset k r g at hx
  change Matrix.of y ∈ Rset k r g at hy
  have hU : Uof k r z' (Matrix.of x) = Uof k r z' (Matrix.of y) := by
    ext c d
    rcases lt_trichotomy c d with h | h | h
    · by_cases hb : blockIdx p.1 c.val = blockIdx p.1 d.val
      · exact congrFun hxy ⟨(c, d), (mem_rootPat p _).2 ⟨h, hb⟩⟩
      · have := lt_of_le_of_ne (blockIdx_mono p.1 _ _ (Fin.le_def.1 h.le)) hb
        rw [blk _ hx _ _ this, blk _ hy _ _ this]
    · rw [h, Uof_diag hx.1, Uof_diag hy.1]
    · rw [Uof_lower_zero hx.1 _ _ h, Uof_lower_zero hy.1 _ _ h]
  suffices h : Matrix.of x = Matrix.of y from h
  generalize Matrix.of x = X at *
  generalize Matrix.of y = Y at *
  have huy := unit_det hy.1.1
  have hc : (g * Y * g⁻¹)⁻¹ * (g * X * g⁻¹) ∈ Nset k r := N.2.1 _ (N.2.2 _ hy.2) _ hx.2
  have e : (g * Y * g⁻¹)⁻¹ * (g * X * g⁻¹) = g * (Y⁻¹ * X) * g⁻¹ := by
    simp only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [e] at hc
  have h2 : g * (Y⁻¹ * X) * g⁻¹ * (g * Fm k r z') = g * Fm k r z' := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    rw [N_F hz' hx.1, hU, ← N_F hz' hy.1, Matrix.nonsing_inv_mul_cancel_left _ _ huy]
  have h3 := zhat_move hz hz' hc N.1 g
  have h4 : Zhat k r z z' (g * (Y⁻¹ * X) * g⁻¹ * g * 1) = Zhat k r z z' g := by
    rw [Zhat_eq, Zhat_eq, Matrix.mul_one, Matrix.mul_assoc _ _ (Fm k r z'), Matrix.mul_assoc _ g (Fm k r z'), h2,
      Matrix.mul_assoc _ g (Fm k r z')]
  have h5 : Zhat k r z z' g * Uof k r z' 1 = Zhat k r z z' g := by
    rw [Zhat_eq, Matrix.mul_assoc _ (Fm k r z'), ← N_F hz' N.1, Matrix.one_mul]
  rw [h4, h5] at h3
  have h6 : (Uof k r z (g * (Y⁻¹ * X) * g⁻¹))ᴴ = 1 := by
    refine ptMat_cancel p ?_
    rw [← hp, zhatO_eq, ← Matrix.mul_assoc, h3, Matrix.one_mul]
  have h7 := eq_one_of_fix hz hz' hg hG hc
    (by rw [N_F hz hc, conjTranspose_eq_one.1 h6, Matrix.mul_one]) h2
  have h8 : X = Y * (g⁻¹ * (g * (Y⁻¹ * X) * g⁻¹) * g) := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ huy]
  rw [h8, h7, Matrix.mul_one, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
end GlobalTheory.SnMass.RootUniq
