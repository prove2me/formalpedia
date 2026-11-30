-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.expansion_norm_bound_of_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:26.47918+00:00
-- url     : https://prove2.me/submissions/697b9cf2-02a6-47aa-996e-ece218688e6d

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_b6.hex_2e.Thm_Formalism_MainNotions_BesselShellMomentBounds_b_ge_of_StdHyp0
import Theorems.hex_ad.hex_ff.Thm_Formalism_MainNotions_BesselShellMomentBounds_coef_smul
import Theorems.hex_3b.hex_a1.Thm_Formalism_MainNotions_BesselShellMomentBounds_dens_nonneg
import Theorems.hex_ec.hex_d3.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2W_eq
import Theorems.hex_56.hex_2e.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2_eq
import Theorems.hex_d2.hex_f7.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2W_smul
import Theorems.hex_1a.hex_23.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2_smul
import Theorems.hex_a7.hex_1e.Thm_Formalism_MainNotions_BesselShellMomentBounds_expansion_norm_unit_bound
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open MeasureTheory Finset
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq Cb : ℝ) (hCg : 1 ≤ Cg) (hM : JMeas D) (hX : ExFam D Ch Cg Cq)
    (hE : Formalism.MainNotions.OnePlaceEstimates.BesselExpansionCoefficientSum D Ch Cg Cq Cb) : Formalism.MainNotions.OnePlaceEstimates.BesselDerivativeIteration D Ch Cg Cq Cb := by
  intro L f μsec ka b κ p hκ hL hR hf hsec α hα
  have hb : 0 < b := by
    have h := b_ge_of_StdHyp0 hL.1 hL.2.2.2.2.2.1
    have : (0 : ℝ) < Cg * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 := by positivity
    linarith
  set B : ℝ := b ^ (2 * Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (∑ l, α l : ℕ)) with hB
  have hBpos : 0 < B := Real.rpow_pos_of_pos hb _
  by_cases htop : jNorm2 L f μsec = ⊤
  · rw [htop, ENNReal.mul_top (by simpa using hBpos)]
    exact le_top
  by_cases h0 : jNorm2 L f μsec = 0
  · rw [h0, mul_zero, nonpos_iff_eq_zero, jNorm2W_eq]
    have hm := (hM L μsec L.Hs L.σ L.lam f hsec L.hσ hf).ennreal_ofReal
    rw [jNorm2_eq, lintegral_eq_zero_iff hm] at h0
    rw [lintegral_eq_zero_iff' ?_]
    · filter_upwards [h0] with q hq
      have : dens L f μsec q ≤ 0 := ENNReal.ofReal_eq_zero.1 hq
      have h2 : dens L f μsec q = 0 := le_antisymm this (dens_nonneg _ _ _ _)
      simp [h2]
    · refine ⟨fun _ => 0, measurable_const, ?_⟩
      filter_upwards [h0] with q hq
      have : dens L f μsec q ≤ 0 := ENNReal.ofReal_eq_zero.1 hq
      have h2 : dens L f μsec q = 0 := le_antisymm this (dens_nonneg _ _ _ _)
      simp [h2]
  set N := jNorm2 L f μsec with hN
  have hNr : 0 < N.toReal := ENNReal.toReal_pos h0 htop
  set c : ℝ := Real.sqrt (N.toReal)⁻¹ with hc
  have hc2 : ‖(c : ℂ)‖ ^ 2 = (N.toReal)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (inv_nonneg.2 hNr.le)]
  have hcN : ENNReal.ofReal (‖(c : ℂ)‖ ^ 2) = N⁻¹ := by
    rw [hc2, ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_toReal htop]
  have h1 : jNorm2 L (fun x => (c : ℂ) • f x) μsec = 1 := by
    rw [jNorm2_smul, hcN]
    exact ENNReal.inv_mul_cancel h0 htop
  have key := expansion_norm_unit_bound D Ch Cg Cq Cb hCg hM hX hE L (fun x => (c : ℂ) • f x) μsec ka b κ p hκ hL hR
    (coef_smul L L.σ c f hf) hsec h1 hb α hα
  rw [jNorm2W_smul, hcN] at key
  calc jNorm2W L f μsec (Dpow α) = N * (N⁻¹ * jNorm2W L f μsec (Dpow α)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
    _ ≤ N * ENNReal.ofReal B := mul_le_mul' le_rfl key
    _ = ENNReal.ofReal B * N := mul_comm _ _
end Formalism.MainNotions.BesselShellMomentBounds
