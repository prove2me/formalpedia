-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.kfin_smoothVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:40:25.510923+00:00
-- url     : https://prove2.me/submissions/b5d88efd-6729-4142-924d-8c3855cc1a26

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_34.hex_2a.Thm_Formalism_MainNotions_BridgeCPX_kfin_mem_Vsub
import Theorems.hex_e4.hex_1c.Thm_Formalism_MainNotions_BridgeCPX_cay1
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_BridgeCPX_cj_mem
import Theorems.hex_a1.hex_cb.Thm_Formalism_MainNotions_BridgeCPX_smooth_vec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_33.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_compact_to_unitary_hermitian
import Theorems.hex_3b.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_exists_highest_weight_unit
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.BridgeLemma Formalism.BasicNotions
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (hadm : HCAdmDS) {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)} (hσ : IsDSHpk k r ε lam σ)
    {v : H} (hv : IsKFinHpk (k := k) (r := r) σ v) : v ∈ smoothVecs (k := k) (r := r) σ := by
  obtain ⟨Pc, hPc, hDS⟩ := hσ
  have hP : IsCay ε (Formalism.QuantumDeterminants.Hpk k r) Pc := ⟨hPc.2, hPc.1.2⟩
  have iP : Pc⁻¹ = Pcᴴ := Matrix.inv_eq_left_inv (cay1 hP)
  have hrep : IsURepOn (UJset ε) (fun g => σ (Pc⁻¹ * g * Pc)) := hDS.2.2.1
  have hirr : IsIrredOn (UJset ε) (fun g => σ (Pc⁻¹ * g * Pc)) := hDS.2.2.2.1
  obtain ⟨w, hw⟩ := exists_highest_weight_unit ε lam _ hDS
  have hw0 : w ≠ 0 := by
    intro h0
    have := hw.1
    rw [h0, norm_zero] at this
    norm_num at this
  have kf : IsKFin ε (fun g => σ (Pc⁻¹ * g * Pc)) v := by
    obtain ⟨S, hfd, hyS, hst⟩ := hv
    exact ⟨S, hfd, hyS, fun g hg u hu => hst _ (compact_to_unitary_hermitian _ _ _ Pc g hPc hg) u hu⟩
  obtain ⟨Φ, hΦ, rfl⟩ := kfin_mem_Vsub hrep hirr (hadm _ ε lam H _ hDS) hw0 kf
  intro g₀ hg₀
  obtain ⟨U, G, hU, hmem, hG, hag⟩ := smooth_vec hrep w hΦ (cj Pc g₀) (cj_mem hP hg₀)
  refine ⟨(cjL Pc) ⁻¹' U, fun g => G (cjL Pc g), hU.preimage (cjL Pc).continuous, hmem,
    hG.comp (cjL Pc).contDiff.contDiffOn (fun g hg => hg), fun g hg hgU => ?_⟩
  have h2 := hag (cj Pc g) hg (cj_mem hP hgU)
  show σ g _ = G (cj Pc g)
  rw [← h2]
  show σ g _ = σ (Pc⁻¹ * cj Pc g * Pc) _
  congr 2
  rw [iP]
  unfold cj
  calc g = (Pcᴴ * Pc) * g * (Pcᴴ * Pc) := by rw [cay1 hP]; simp
    _ = Pcᴴ * (Pc * g * Pcᴴ) * Pc := by simp only [Matrix.mul_assoc]
end Formalism.MainNotions.BridgeCPX
