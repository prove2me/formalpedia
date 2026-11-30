-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:15:48.39452+00:00
-- url     : https://prove2.me/submissions/a2e8a2c4-54c5-4e61-a555-6fe81ce44418

import Definitions.hex_d0.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GSteps
import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
import Theorems.hex_91.hex_30.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lstar_apply
import Theorems.hex_93.hex_00.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lstar_mul
import Theorems.hex_70.hex_2f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lstar_add
import Theorems.hex_5a.hex_fc.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lstar_one
import Theorems.hex_1c.hex_58.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_mem_head
import Theorems.hex_93.hex_e0.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_col_mul
import Theorems.hex_aa.hex_91.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_QE
import Theorems.hex_b3.hex_62.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_EP
import Theorems.hex_c8.hex_70.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_EK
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
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {R : Type} [CommRing R] {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (σ : R →+* R) (Z₁ Z₂ Zσ₁ Zσ₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (ε : R) (hs₁ : Zσ₁ = -lstar σ Z₁ + ε • liftE r) (hs₂ : Zσ₂ = -lstar σ Z₂ + ε • liftE r)
    (hc₁ : ∀ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Z₁ * A = Z₁ * B → A = B)
    (hc₂ : ∀ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Z₂ * A = Z₂ * B → A = B)
    (P Q P₂ Q₂ K K' : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (h1 : P * Z₁ = Z₂ * Q) (h2 : P₂ * Z₂ = Z₁ * Q₂) (hK : P₂ * P = 1 + Z₁ * K) (hK' : P * P₂ = 1 + Z₂ * K')
    (hPl : ∀ i, P i (Fin.last r) = if i = Fin.last r then 1 else 0)
    (hP₂l : ∀ i, P₂ i (Fin.last r) = if i = Fin.last r then 1 else 0)
    (hQl : ∀ j, Q (Fin.last r) j = if j = Fin.last r then 1 else 0)
    (hQ₂l : ∀ j, Q₂ (Fin.last r) j = if j = Fin.last r then 1 else 0)
    (hKc : ∀ i, K i (Fin.last r) = 0) (hK'c : ∀ i, K' i (Fin.last r) = 0) :
    ∃ γ' : IsoMbe Zσ₁ Zσ₂,
      (∀ w, γ'.1 (Submodule.Quotient.mk w) = Submodule.Quotient.mk ((lstar σ Q₂).mulVec w)) ∧
      ∀ w : Fin (r + 1) → R, ∃ m : Fin (r + 1) → R, m (Fin.last r) = 0 ∧
        (lstar σ Q).mulVec ((lstar σ Q₂).mulVec w) = w + Zσ₁.mulVec m := by

  have hQQ : Q₂ * Q = 1 + K * Z₁ := by
    apply hc₁
    calc Z₁ * (Q₂ * Q) = P₂ * (P * Z₁) := by rw [h1, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc]
      _ = (P₂ * P) * Z₁ := by rw [Matrix.mul_assoc]
      _ = Z₁ * (1 + K * Z₁) := by rw [hK, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
  have hQQ' : Q * Q₂ = 1 + K' * Z₂ := by
    apply hc₂
    calc Z₂ * (Q * Q₂) = P * (P₂ * Z₂) := by rw [h2, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc]
      _ = (P * P₂) * Z₂ := by rw [Matrix.mul_assoc]
      _ = Z₂ * (1 + K' * Z₂) := by rw [hK', Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
  have hst₁ : lstar σ Z₁ = ε • liftE r - Zσ₁ := by rw [hs₁]; abel
  have hst₂ : lstar σ Z₂ = ε • liftE r - Zσ₂ := by rw [hs₂]; abel

  have hA : lstar σ Q₂ * Zσ₁ = Zσ₂ * lstar σ P₂ := by
    have e1 : lstar σ Q₂ * lstar σ Z₁ = lstar σ Z₂ * lstar σ P₂ := by rw [← lstar_mul, ← lstar_mul, h2]
    rw [hs₁, hs₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, e1, Matrix.mul_smul,
      Matrix.smul_mul, lift_QE σ Q₂ hQ₂l, lift_EP σ P₂ hP₂l]
  have hB : lstar σ Q * Zσ₂ = Zσ₁ * lstar σ P := by
    have e1 : lstar σ Q * lstar σ Z₂ = lstar σ Z₁ * lstar σ P := by rw [← lstar_mul, ← lstar_mul, h1]
    rw [hs₁, hs₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, e1, Matrix.mul_smul,
      Matrix.smul_mul, lift_QE σ Q hQl, lift_EP σ P hPl]

  have hBA : lstar σ Q * lstar σ Q₂ = 1 - Zσ₁ * lstar σ K := by
    rw [← lstar_mul, hQQ, lstar_add, lstar_one, lstar_mul, hst₁, Matrix.sub_mul, Matrix.smul_mul,
      lift_EK σ K hKc, smul_zero, zero_sub, sub_eq_add_neg]
  have hAB : lstar σ Q₂ * lstar σ Q = 1 - Zσ₂ * lstar σ K' := by
    rw [← lstar_mul, hQQ', lstar_add, lstar_one, lstar_mul, hst₂, Matrix.sub_mul, Matrix.smul_mul,
      lift_EK σ K' hK'c, smul_zero, zero_sub, sub_eq_add_neg]
  have hlastK : ∀ (K₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) R), (∀ i, K₀ i (Fin.last r) = 0) →
      ∀ w, ((lstar σ K₀).mulVec w) (Fin.last r) = 0 := by
    intro K₀ h w
    simp [Matrix.mulVec, dotProduct, lstar_apply, h]
  have hmapA : ∀ a : Fin r, (lstar σ Q₂).mulVec (fun i => Zσ₁ i a.castSucc) ∈ headCols Zσ₂ := by
    intro a
    rw [← lift_col_mul, hA, lift_col_mul]
    apply lift_mem_head
    rw [lstar_apply, hP₂l]; simp [Fin.castSucc_ne_last]
  have hmapB : ∀ a : Fin r, (lstar σ Q).mulVec (fun i => Zσ₂ i a.castSucc) ∈ headCols Zσ₁ := by
    intro a
    rw [← lift_col_mul, hB, lift_col_mul]
    apply lift_mem_head
    rw [lstar_apply, hPl]; simp [Fin.castSucc_ne_last]
  have hcompBA : ∀ w, (lstar σ Q).mulVec ((lstar σ Q₂).mulVec w) - w ∈ headCols Zσ₁ := by
    intro w
    rw [Matrix.mulVec_mulVec, hBA, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel_left, ← Matrix.mulVec_mulVec]
    exact Submodule.neg_mem _ (lift_mem_head _ _ (hlastK K hKc w))
  have hcompAB : ∀ w, (lstar σ Q₂).mulVec ((lstar σ Q).mulVec w) - w ∈ headCols Zσ₂ := by
    intro w
    rw [Matrix.mulVec_mulVec, hAB, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel_left, ← Matrix.mulVec_mulVec]
    exact Submodule.neg_mem _ (lift_mem_head _ _ (hlastK K' hK'c w))
  let φ := liftEquiv Zσ₁ Zσ₂ (lstar σ Q₂) (lstar σ Q) hmapA hmapB hcompBA hcompAB
  have hb : φ (bCls Zσ₁) = bCls Zσ₂ := by
    show Submodule.Quotient.mk ((lstar σ Q₂).mulVec fun i => Zσ₁ i (Fin.last r)) = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, ← lift_col_mul, hA, lift_col_mul]
    have : (fun i => Zσ₂ i (Fin.last r)) = Zσ₂.mulVec (Pi.single (Fin.last r) 1) := by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [this, ← Matrix.mulVec_sub]
    apply lift_mem_head
    simp [lstar_apply, hP₂l]
  have he : φ (eCl Zσ₁) = eCl Zσ₂ := by
    show Submodule.Quotient.mk ((lstar σ Q₂).mulVec (Pi.single (Fin.last r) 1)) = Submodule.Quotient.mk _
    congr 1
    funext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, lstar_apply, hQ₂l]
  refine ⟨⟨φ, hb, he⟩, fun w => rfl, fun w => ⟨-(lstar σ K).mulVec w, by simp [hlastK K hKc w], ?_⟩⟩
  rw [Matrix.mulVec_mulVec, hBA, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec,
    sub_eq_add_neg]
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
