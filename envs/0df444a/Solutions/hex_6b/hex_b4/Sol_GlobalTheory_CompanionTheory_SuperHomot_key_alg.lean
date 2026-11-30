-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuperHomot.key_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:07:59.762035+00:00
-- url     : https://prove2.me/submissions/c1560975-6c9b-47d9-9735-981ac72fe63d

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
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
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
namespace GlobalTheory.CompanionTheory.SuperHomot
theorem _root_.solution {W : Type*} [Ring W] [Algebra ℂ W] (tr : W →ₗ[ℂ] ℂ) (htr : ∀ X Y, tr (X * Y) = tr (Y * X))
    (e c L1 L2 : I → W) (Γ Sv k : W) (s : ℂ) (x : I → ℂ)
    (hec : ∀ i j, e i * c j + c j * e i = if i = j then 1 else 0)
    (hΓc : ∀ i, Γ * c i = -(c i * Γ))
    (hΓS : Γ * Sv = Sv * Γ) (hSe : ∀ i, Sv * e i = s • (e i * Sv))
    (hΓL : ∀ i, Γ * L2 i = L2 i * Γ)
    (hch : ∑ i, e i * L1 i + ∑ i, L2 i * e i = 0) :
    tr (Γ * (∑ i, e i * Sv * c i) * k) + tr (Γ * Sv * ∑ i, x i • L1 i) =
      ∑ i, (tr (Γ * e i * Sv * c i * k) +
        tr (Γ * e i * Sv * (∑ j, x j • c j) * (s • L1 i + L2 i))) := by
  set J := ∑ j, x j • c j with hJ
  have hΓJ : Γ * J = -(J * Γ) := by
    simp only [hJ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_smul_comm, smul_mul_assoc, hΓc, smul_neg]
  have hanti : ∀ i, e i * J + J * e i = x i • 1 := by
    intro i
    simp only [hJ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, hec]
    simp
  have h1 : ∀ i, tr (Γ * e i * Sv * J * (s • L1 i)) = tr (Γ * Sv * (e i * J * L1 i)) := by
    intro i
    have h : Γ * e i * Sv * J * (s • L1 i) = Γ * (s • (e i * Sv)) * J * L1 i := by
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [h, ← hSe]; simp only [mul_assoc]
  have h2 : ∀ i, tr (Γ * e i * Sv * J * L2 i) = - tr (Γ * Sv * (J * (L2 i * e i))) := by
    intro i
    rw [show Γ * e i * Sv * J * L2 i = (Γ * e i) * (Sv * J * L2 i) by simp only [mul_assoc], htr]
    have h : Sv * J * L2 i * (Γ * e i) = -(Γ * Sv * (J * (L2 i * e i))) := by
      calc Sv * J * L2 i * (Γ * e i) = Sv * J * (L2 i * Γ) * e i := by simp only [mul_assoc]
        _ = Sv * (J * Γ) * L2 i * e i := by rw [← hΓL]; simp only [mul_assoc]
        _ = Sv * (-(Γ * J)) * L2 i * e i := by rw [hΓJ, neg_neg]
        _ = -((Sv * Γ) * J * L2 i * e i) := by simp only [mul_neg, neg_mul, mul_assoc]
        _ = _ := by rw [← hΓS]; simp only [mul_assoc]
    rw [h, map_neg]
  have hsum : ∑ i, L2 i * e i = -∑ i, e i * L1 i := eq_neg_of_add_eq_zero_right hch
  have h3 : ∑ i, tr (Γ * Sv * (J * (L2 i * e i))) = -∑ i, tr (Γ * Sv * (J * (e i * L1 i))) := by
    rw [← map_sum, ← map_sum, ← map_neg, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    simp only [mul_neg]
  have h4 : tr (Γ * Sv * ∑ i, x i • L1 i) =
      ∑ i, tr (Γ * Sv * (e i * J * L1 i)) + ∑ i, tr (Γ * Sv * (J * (e i * L1 i))) := by
    rw [← Finset.sum_add_distrib]
    simp only [← map_add]
    rw [← map_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hanti i
    rw [← mul_add]
    congr 1
    rw [← mul_assoc J, ← add_mul, h]
    simp
  have h5 : tr (Γ * (∑ i, e i * Sv * c i) * k) = ∑ i, tr (Γ * e i * Sv * c i * k) := by
    rw [← map_sum]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [h5, h4, Finset.sum_add_distrib]
  congr 1
  simp only [mul_add, map_add, h1, h2, Finset.sum_add_distrib, Finset.sum_neg_distrib, h3, neg_neg]
end GlobalTheory.CompanionTheory.SuperHomot
