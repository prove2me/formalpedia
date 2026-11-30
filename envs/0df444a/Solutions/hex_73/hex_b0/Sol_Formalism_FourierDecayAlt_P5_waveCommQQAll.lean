-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.waveCommQQAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:34:18.443669+00:00
-- url     : https://prove2.me/submissions/3577812f-9a13-4e61-808c-2cf85baef348

import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Theorems.hex_59.hex_f9.Thm_Formalism_FourierDecayAlt_P5_mulOp_comm_op
import Theorems.hex_84.hex_ae.Thm_Formalism_FourierDecayAlt_P5_comm_xt_of_fsv_smul_endomorphism
import Theorems.hex_d1.hex_d2.Thm_Formalism_FourierDecayAlt_P5_mem_cenW_of
import Theorems.hex_42.hex_c2.Thm_Formalism_FourierDecayAlt_P5_star_mem_cenW
import Theorems.hex_58.hex_80.Thm_Formalism_FourierDecayAlt_P5_tprod_mem
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e



set_option autoImplicit false
open scoped ComplexConjugate ContDiff
open Filter Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution : WaveCommQQAll := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 hD
  obtain ⟨-, -, hL, hQQ, -⟩ := hD
  obtain ⟨hp, -, hc, hci, -⟩ := hL
  intro l s Wv Wv' hW hW' Y a b
  have hW1 : ∀ (Φ : RadSp P.k P.r z z' π π') c g, (Wv Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g =
      fsv s (c l) • (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g := hW
  have hW2 : ∀ (Φ : RadSp P.k P.r z z' π π') c g, (Wv' Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g =
      fsv (-s) (c l) • (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g := hW'
  set T := cenW Wv Wv' with hT
  have hop : ∀ l' : Fin P.r, l' ≠ l → ∀ i, mkP (X.op l' i) (X.op l' i) ∈ T ∧ True := by
    intro l' hl' i
    exact ⟨mem_cenW_of (mulOp_comm_op X Wv s l hW1 hl' i) (mulOp_comm_op X Wv' (-s) l hW2 hl' i)
      (mulOp_comm_op X Wv s l hW1 hl' i) (mulOp_comm_op X Wv' (-s) l hW2 hl' i), trivial⟩
  have hcomm : ∀ l' : Fin P.r, l' ≠ l → ∀ i j, mkP (X.op l' i) (X.op l' j) ∈ T := by
    intro l' hl' i j
    exact mem_cenW_of (mulOp_comm_op X Wv s l hW1 hl' i) (mulOp_comm_op X Wv' (-s) l hW2 hl' i)
      (mulOp_comm_op X Wv s l hW1 hl' j) (mulOp_comm_op X Wv' (-s) l hW2 hl' j)
  have hneg : ∀ (A : Module.End ℂ (RadSp P.k P.r z z' π π')) (W : Module.End ℂ (RadSp P.k P.r z z' π π')),
      W * A = A * W → W * -A = -A * W := by
    intro A W h; rw [mul_neg, neg_mul, h]
  have hs : ∀ l' : Fin P.r, l.val < l'.val → L.p l' ∈ T ∧ L.c l' ∈ T ∧ L.ci l' ∈ T := by
    intro l' hl'
    have hne : l' ≠ l := fun h => by rw [h] at hl'; exact lt_irrefl _ hl'
    refine ⟨?_, ?_, ?_⟩
    · rw [hp l']
      exact mem_cenW_of (mulOp_comm_op X Wv s l hW1 hne 0) (mulOp_comm_op X Wv' (-s) l hW2 hne 0)
        (hneg _ _ (mulOp_comm_op X Wv s l hW1 hne 3)) (hneg _ _ (mulOp_comm_op X Wv' (-s) l hW2 hne 3))
    · rw [hc l']; exact hcomm l' hne 1 4
    · rw [hci l']; exact hcomm l' hne 2 5
  have hQ : ∀ a b, st.QQ Y a b ∈ T := by
    intro a b
    rw [hQQ Y, Matrix.smul_apply]
    refine T.smul_mem ?_ _
    simp only [ActualOps.QQ, Matrix.of_apply]
    exact mem_cenW_of (comm_xt_of_fsv_smul_endomorphism X Wv s l hW1 Y a b) (comm_xt_of_fsv_smul_endomorphism X Wv' (-s) l hW2 Y a b)
      (comm_xt_of_fsv_smul_endomorphism X Wv s l hW1 (star Y) b a) (comm_xt_of_fsv_smul_endomorphism X Wv' (-s) l hW2 (star Y) b a)
  have hA := tprod_mem L T l.val hs (star Y) (l.succ.val) (by simp)
  have hB := tprod_mem L T l.val hs Y (l.succ.val) (by simp)
  have hmem : QQi L st l.succ Y a b ∈ T := by
    simp only [QQi, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine T.sum_mem fun c _ => T.mul_mem (T.sum_mem fun d _ => T.mul_mem (star_mem_cenW (hA d a)) (hQ d c)) (hB c b)
  rw [hT, cenW, Subalgebra.mem_centralizer_iff] at hmem
  exact hmem _ (by simp)
end Formalism.FourierDecayAlt.P5
