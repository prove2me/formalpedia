-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.Cls_ldM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:21.498484+00:00
-- url     : https://prove2.me/submissions/45a223bc-3392-4fd7-80a4-5769e8c07aba

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_ef.hex_55.Thm_Formalism_MainNotions_BridgeCPX_rep_mul
import Theorems.hex_7b.hex_c1.Thm_Formalism_MainNotions_BridgeCPX_rep_inner_left
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_BridgeCPX_umat_expG
import Theorems.hex_76.hex_a5.Thm_Formalism_MainNotions_BridgeCPX_inG_neg
import Theorems.hex_6c.hex_e8.Thm_Formalism_MainNotions_BridgeCPX_expG_neg_inv
import Theorems.hex_3b.hex_3b.Thm_Formalism_MainNotions_BridgeCPX_Vsub_deriv
import Theorems.hex_15.hex_cd.Thm_Formalism_MainNotions_BridgeCPX_cj_mul
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_BridgeCPX_cj_mem
import Theorems.hex_cb.hex_05.Thm_Formalism_MainNotions_BridgeCPX_cj_lie
import Theorems.hex_dc.hex_2c.Thm_Formalism_MainNotions_BridgeCPX_cj_exp
import Theorems.hex_66.hex_01.Thm_Formalism_MainNotions_BridgeCPX_cj_smul
import Theorems.hex_d1.hex_57.Thm_Formalism_MainNotions_BridgeCPX_exists_UJ
import Theorems.hex_a6.hex_3a.Thm_Formalism_MainNotions_BridgeCPX_UH_exp_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData Formalism.BasicNotions
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (hP : IsCay ε Hm Pc) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    (w : H) {F : Matrix (Fin n) (Fin n) ℂ → V} (hF : Cls Hm Pc hσ w F) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : Xᴴ * Hm + Hm * X = 0) : Cls Hm Pc hσ w (ldM X F) := by
  obtain ⟨ι, _, x', x, c, hx', hx, hF⟩ := hF
  have hXJ := cj_lie hP hX
  choose y hy hder using fun i => Vsub_deriv hσ w (hx' i) (inG_neg hXJ)
  refine ⟨ι, inferInstance, y, x, c, hy, hx, fun g hg => ?_⟩
  unfold ldM
  obtain ⟨γ, hγ⟩ := exists_UJ (cj_mem hP hg)
  have e1 : (fun t : ℝ => F (NormedSpace.exp ((t : ℂ) • X) * g)) =
      fun t : ℝ => ∑ i, ⟪σ (NormedSpace.exp ((t : ℂ) • (-cj Pc X))) (x' i), σ (umat γ) (x i)⟫_ℂ • c i := by
    funext t
    rw [hF _ (UH_exp_mul hP hg hX t)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [cj_mul hP, cj_exp hP, cj_smul, ← hγ, ← umat_expG hXJ t, ← umat_expG (inG_neg hXJ) t]
    have h2 : umat (expG ε (cj Pc X) t) * umat γ = umat (expG ε (cj Pc X) t * γ) := rfl
    rw [h2, rep_mul hσ, rep_inner_left hσ (expG ε (-cj Pc X) t), expG_neg_inv hXJ]
  rw [e1]
  have hd : HasDerivAt (fun t : ℝ => ∑ i, ⟪σ (NormedSpace.exp ((t : ℂ) • (-cj Pc X))) (x' i), σ (umat γ) (x i)⟫_ℂ • c i)
      (∑ i, ⟪y i, σ (umat γ) (x i)⟫_ℂ • c i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have h3 := HasDerivAt.inner ℂ (hder i) (hasDerivAt_const (0 : ℝ) (σ (umat γ) (x i)))
    simp only [inner_zero_right, zero_add] at h3
    exact h3.smul_const (c i)
  rw [hd.deriv, ← hγ]
end Formalism.MainNotions.BridgeCPX
