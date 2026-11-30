-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.uniq_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:42:11.205167+00:00
-- url     : https://prove2.me/submissions/ad537d88-ec76-4d6e-9365-3f9cb3b86e35

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Theorems.hex_a4.hex_cc.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_vecMul_gramC_inl
import Theorems.hex_8c.hex_87.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_vecMul_gramC_inr
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hcj : ∀ x, cj (cj x) = x) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
  (hu : IsUnit (Z.map O.subtype).det) (T T' : E)
  (hG : IsUnit (gramC cj (Z.map O.subtype) T T').det)
include hcj hu hG
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
theorem _root_.solution (d d' : E)
    (h1 : d = (Z.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) * (T * d'))
    (h2 : d' = cj ((Z.map O.subtype)⁻¹ (Fin.last r) (Fin.last r)) * (T' * d)) :
    d = 0 ∧ d' = 0 := by
  set Ze := Z.map O.subtype with hZe
  set P := Ze⁻¹ with hP
  let c : Ix r → E := Sum.elim (fun a => cj (P (Fin.last r) a) * (T' * d)) (fun a => P a (Fin.last r) * (T * d'))
  have hZP : Ze * P = 1 := Matrix.mul_nonsing_inv _ hu
  have hPZ : P * Ze = 1 := Matrix.nonsing_inv_mul _ hu
  have hc0 : Matrix.vecMul c (gramC cj Ze T T') = 0 := by
    funext i
    rcases i with b | b
    · rw [vecMul_gramC_inl]
      have e1 := congrFun (congrFun hZP b) (Fin.last r)
      rw [Matrix.mul_apply, Matrix.one_apply] at e1
      have : ∑ a, c (Sum.inr a) * Ze b a = (∑ a, Ze b a * P a (Fin.last r)) * (T * d') := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by simp only [c, Sum.elim_inr]; ring
      rw [this, e1]
      simp only [c, Sum.elim_inl, Pi.zero_apply]
      by_cases hb : b = Fin.last r
      · simp only [hb, if_true]
        rw [h2]; ring
      · simp [hb]
    · rw [vecMul_gramC_inr]
      have e1 := congrFun (congrFun hPZ (Fin.last r)) b
      rw [Matrix.mul_apply, Matrix.one_apply] at e1
      have : ∑ a, c (Sum.inl a) * cj (Ze a b) = cj (∑ a, P (Fin.last r) a * Ze a b) * (T' * d) := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by simp only [c, Sum.elim_inl, map_mul]; ring
      rw [this, e1]
      simp only [c, Sum.elim_inr, Pi.zero_apply]
      by_cases hb : b = Fin.last r
      · simp only [hb, if_true, map_one]
        rw [h1]; ring
      · simp [hb, Ne.symm hb]
  have hc : c = 0 := by
    have : c = Matrix.vecMul (Matrix.vecMul c (gramC cj Ze T T')) (gramC cj Ze T T')⁻¹ := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one]
    rw [this, hc0, Matrix.zero_vecMul]
  have ed : d = c (Sum.inr (Fin.last r)) := by simp only [c, Sum.elim_inr]; rw [h1]
  have ed' : d' = c (Sum.inl (Fin.last r)) := by simp only [c, Sum.elim_inl]; rw [h2]
  rw [hc] at ed ed'
  exact ⟨ed, ed'⟩
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
