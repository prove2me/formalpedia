-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.foComm_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:42:36.922158+00:00
-- url     : https://prove2.me/submissions/932932c7-f385-48b3-907b-1d6c1b910647

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_65.hex_9e.Thm_GlobalTheory_TorsionForm_FibreSq_hasFDerivAt_foComm_term
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {V K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype K] {m : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (c : K → V → ℂ) (ε : K → Ext m →L[ℂ] Ext m) (v : K → V → V)
    (Z : V → Ext m →L[ℂ] Ext m) (ρ : V → ℂ) (s : V → Ext m) (P : V) (vt : K → Bool)
    (hρ : ContDiffAt ℝ 2 ρ P) (hs : DifferentiableAt ℝ s P) (hc : ∀ k, DifferentiableAt ℝ (c k) P)
    (hv : ∀ k, DifferentiableAt ℝ (v k) P)
    (h1 : ∀ k, vt k = true → fderiv ℝ ρ P (v k P) = 0)
    (h2 : ∀ j k, vt j = true → vt k = true → fderiv ℝ (fderiv ℝ ρ) P (v j P) (v k P) = 0)
    (h3 : ∀ k, vt k = false → fderiv ℝ (c k) P = 0)
    (h4 : ∀ k w, fderiv ℝ ρ P (fderiv ℝ (v k) P w) = 0)
    (h5 : ∀ j k, vt k = false → ∀ w, ε j (ε k w) = -ε k (ε j w))
    (h6 : ∀ k, vt k = false → ∀ w, Z P (ε k w) = -ε k (Z P w)) :
    foComm c ε v ρ P (foOp c ε v Z s P) + foOp c ε v Z (fun Q => foComm c ε v ρ Q (s Q)) P = 0 := by
  have hρ' : DifferentiableAt ℝ (fderiv ℝ ρ) P :=
    (hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hρ.isSymmSndFDerivAt (by simp)
  have hd : ∀ w, fderiv ℝ (fun Q => foComm c ε v ρ Q (s Q)) P w =
      ∑ k, ((c k P * fderiv ℝ (fderiv ℝ ρ) P w (v k P)) • ε k (s P) +
        (c k P * fderiv ℝ ρ P (v k P)) • ε k (fderiv ℝ s P w)) := by
    intro w
    unfold foComm
    rw [fderiv_fun_sum fun k _ =>
      (hasFDerivAt_foComm_term (c k) (ε k) (v k) ρ s P hρ' hs (hc k) (hv k)).1,
      ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hasFDerivAt_foComm_term (c k) (ε k) (v k) ρ s P hρ' hs (hc k) (hv k)).2, h4]
    cases hk : vt k
    · simp [h3 k hk]
    · simp [h1 k hk]

  set X : Ext m := ∑ j, ∑ k,
    (c j P * c k P * fderiv ℝ (fderiv ℝ ρ) P (v j P) (v k P)) • ε j (ε k (s P)) with hX
  have hX0 : X = 0 := by
    have : X = -X := by
      conv_rhs => rw [hX, Finset.sum_comm]
      rw [hX, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsymm (v k P) (v j P), mul_comm (c k P)]
      cases hk : vt k
      · rw [h5 j k hk, smul_neg]
      · cases hj : vt j
        · rw [h5 k j hj, smul_neg, neg_neg]
        · simp [h2 j k hj hk]
    have h2X : (2 : ℂ) • X = 0 := by rw [two_smul]; nth_rewrite 1 [this]; simp
    simpa using h2X
  have hY : ∀ k, (c k P * fderiv ℝ ρ P (v k P)) • ε k (foOp c ε v Z s P) +
      (∑ j, c j P • ε j ((c k P * fderiv ℝ ρ P (v k P)) • ε k (fderiv ℝ s P (v j P))) +
        Z P ((c k P * fderiv ℝ ρ P (v k P)) • ε k (s P))) = 0 := by
    intro k
    cases hk : vt k
    · simp only [foOp, map_add, map_sum, map_smul, h5 _ k hk, h6 k hk, smul_add, Finset.smul_sum,
        smul_neg, Finset.sum_neg_distrib, smul_comm (c _ P) (c k P * _)]
      abel
    · simp [h1 k hk]
  have e : foOp c ε v Z (fun Q => foComm c ε v ρ Q (s Q)) P = X +
      ∑ k, (∑ j, c j P • ε j ((c k P * fderiv ℝ ρ P (v k P)) • ε k (fderiv ℝ s P (v j P))) +
        Z P ((c k P * fderiv ℝ ρ P (v k P)) • ε k (s P))) := by
    rw [foOp, Finset.sum_add_distrib, Finset.sum_comm, ← add_assoc, hX, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_add, map_smul, smul_add, smul_smul, mul_assoc]
    · rw [foComm, map_sum]
  rw [e, hX0, zero_add, foComm, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ => hY k
end GlobalTheory.TorsionForm.FibreSq
