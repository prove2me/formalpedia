-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.formC_eqG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:57:49.147154+00:00
-- url     : https://prove2.me/submissions/e0ad8675-f3bf-4541-bd25-22f340df40f0

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Theorems.hex_b1.hex_89.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_mulVec_single_apply__414edc99b31b
import Theorems.hex_7b.hex_7f.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_inl_eq
import Theorems.hex_33.hex_fc.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_inr_eq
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
theorem _root_.solution (Y W : Ix r → O) :
    formC O cj (Z.map O.subtype) T T' Y W =
      bRaw O cj Z (fun j => Y (Sum.inl j)) (fun j => W (Sum.inr j)) +
        cj (bRaw O cj Z (fun j => W (Sum.inl j)) (fun j => Y (Sum.inr j))) +
        T' * cG O cj Z T T' Y (Sum.inr (Fin.last r)) *
          cj (lamC (Z.map O.subtype) (fun j => (W (Sum.inl j) : E))) +
        T * cG O cj Z T T' Y (Sum.inl (Fin.last r)) *
          cj (lamStarC cj (Z.map O.subtype) (fun j => (W (Sum.inr j) : E))) := by
  set Ze := Z.map O.subtype with hZe
  set c := cG O cj Z T T' Y with hc
  have hf : formC O cj Ze T T' Y W = ∑ j, c j * cj (W j : E) := by
    simp only [formC, hc, cG, Matrix.vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]

  have hA : ∑ b, c (Sum.inr b) * cj (W (Sum.inr b) : E) =
      bRaw O cj Z (fun j => Y (Sum.inl j)) (fun j => W (Sum.inr j)) +
        T * c (Sum.inl (Fin.last r)) * cj (lamStarC cj Ze (fun j => (W (Sum.inr j) : E))) := by
    have hPy : Ze⁻¹.mulVec (fun j => (Y (Sum.inl j) : E)) =
        (fun a => c (Sum.inr a)) - Ze⁻¹.mulVec (Pi.single (Fin.last r) (T * c (Sum.inl (Fin.last r)))) := by
      rw [inl_eq O cj Z T T' hG Y, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mulVec]
    have hB : bRaw O cj Z (fun j => Y (Sum.inl j)) (fun j => W (Sum.inr j)) =
        ∑ j, cj (W (Sum.inr j) : E) * (c (Sum.inr j) - Ze⁻¹ j (Fin.last r) * (T * c (Sum.inl (Fin.last r)))) := by
      unfold bRaw
      rw [← hZe, hPy]
      simp only [Pi.sub_apply, mulVec_single_apply']
    have hL : cj (lamStarC cj Ze (fun j => (W (Sum.inr j) : E))) =
        ∑ j, Ze⁻¹ j (Fin.last r) * cj (W (Sum.inr j) : E) := by
      simp only [lamStarC, map_sum, map_mul, hcj]
    rw [hB, hL, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

  have hB' : ∑ a, c (Sum.inl a) * cj (W (Sum.inl a) : E) =
      cj (bRaw O cj Z (fun j => W (Sum.inl j)) (fun j => Y (Sum.inr j))) +
        T' * c (Sum.inr (Fin.last r)) * cj (lamC Ze (fun j => (W (Sum.inl j) : E))) := by
    set pw := Ze⁻¹.mulVec (fun j => (W (Sum.inl j) : E)) with hpw
    have h2 : Ze.mulVec pw = fun j => (W (Sum.inl j) : E) := by
      rw [hpw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    have hw : ∀ a, cj (W (Sum.inl a) : E) = ∑ k, cj (Ze a k) * cj (pw k) := by
      intro a
      have := congrFun h2 a
      rw [← this]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hy' : ∀ k, ∑ a, c (Sum.inl a) * cj (Ze a k) =
        (Y (Sum.inr k) : E) + if k = Fin.last r then T' * c (Sum.inr (Fin.last r)) else 0 := by
      intro k
      have := congrFun (inr_eq O cj Z T T' hG Y) k
      simp only [Pi.sub_apply, Pi.single_apply] at this
      rw [this, sub_add_cancel]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hl : lamC Ze (fun j => (W (Sum.inl j) : E)) = pw (Fin.last r) := rfl
    have hb : cj (bRaw O cj Z (fun j => W (Sum.inl j)) (fun j => Y (Sum.inr j))) =
        ∑ k, (Y (Sum.inr k) : E) * cj (pw k) := by
      unfold bRaw
      rw [← hZe, ← hpw]
      simp only [map_sum, map_mul, hcj]
    calc ∑ a, c (Sum.inl a) * cj (W (Sum.inl a) : E)
        = ∑ k, cj (pw k) * ∑ a, c (Sum.inl a) * cj (Ze a k) := by
          simp only [hw, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ k, cj (pw k) * ((Y (Sum.inr k) : E) +
            if k = Fin.last r then T' * c (Sum.inr (Fin.last r)) else 0) := by
          simp only [hy']
      _ = _ := by
          rw [hb, hl]
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
          · ring
  rw [hf, Fintype.sum_sum_type, hA, hB']
  ring
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
