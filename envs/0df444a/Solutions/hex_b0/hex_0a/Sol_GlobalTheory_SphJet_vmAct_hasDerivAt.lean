-- Prove2me | solution 1 for GlobalTheory.SphJet.vmAct_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:38.772731+00:00
-- url     : https://prove2.me/submissions/8f7ad5e4-1c0e-43c3-8b01-6d585444de6d

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK
import Theorems.hex_e1.hex_a3.Thm_GlobalTheory_SphJet_vmstab_hasDerivAt_entry
import Theorems.hex_f7.hex_e7.Thm_GlobalTheory_SphJet_vmAct_apply
import Theorems.hex_1d.hex_23.Thm_GlobalTheory_SphJet_vmGen_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_SphJet_formOf_apply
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
attribute [local simp] GlobalTheory.SphJet.formOf_apply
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
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
variable {n : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace GlobalTheory.SphJet
theorem _root_.solution (τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)) (h1 : τ 1 = 1)
    (a₀ : W →ₗ[ℂ] W) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hd : ∀ v, HasDerivAt (fun t : ℝ => τ (NormedSpace.exp ((t : ℂ) • Y))ᴴ v) (a₀ v) 0)
    (G : PiLp 2 (fun _ : Fin n × Fin n => W)) :
    HasDerivAt (fun t : ℝ => vmAct τ (NormedSpace.exp ((t : ℂ) • Y)) G) (vmGen a₀ Y G) 0 := by
  have hc := fun p q : Fin n × Fin n =>
    (vmstab_hasDerivAt_entry Y p.1 q.1).mul (vmstab_hasDerivAt_entry Y p.2 q.2).star
  have hφ : HasDerivAt (fun t : ℝ => fun q : Fin n × Fin n => ∑ p : Fin n × Fin n,
      (NormedSpace.exp ((t : ℂ) • Y) p.1 q.1 * star (NormedSpace.exp ((t : ℂ) • Y) p.2 q.2)) •
        τ (NormedSpace.exp ((t : ℂ) • Y))ᴴ (G p))
      (fun q => ∑ p : Fin n × Fin n,
        ((NormedSpace.exp (((0 : ℝ) : ℂ) • Y) p.1 q.1 * star (NormedSpace.exp (((0 : ℝ) : ℂ) • Y) p.2 q.2)) • a₀ (G p) +
        (Y p.1 q.1 * star (NormedSpace.exp (((0 : ℝ) : ℂ) • Y) p.2 q.2) +
          NormedSpace.exp (((0 : ℝ) : ℂ) • Y) p.1 q.1 * star (Y p.2 q.2)) •
          τ (NormedSpace.exp (((0 : ℝ) : ℂ) • Y))ᴴ (G p))) 0 :=
    hasDerivAt_pi.2 fun q => HasDerivAt.fun_sum fun p _ => (hc p q).smul (hd (G p))
  have h3 := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin n => W)).symm :
    (∀ _ : Fin n × Fin n, W) →L[ℝ] PiLp 2 (fun _ : Fin n × Fin n => W)).hasFDerivAt.comp_hasDerivAt 0 hφ
  have hfun : (fun t : ℝ => vmAct τ (NormedSpace.exp ((t : ℂ) • Y)) G) =
      ⇑((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin n => W)).symm :
        (∀ _ : Fin n × Fin n, W) →L[ℝ] PiLp 2 (fun _ : Fin n × Fin n => W)) ∘
      (fun t : ℝ => fun q : Fin n × Fin n => ∑ p : Fin n × Fin n,
        (NormedSpace.exp ((t : ℂ) • Y) p.1 q.1 * star (NormedSpace.exp ((t : ℂ) • Y) p.2 q.2)) •
          τ (NormedSpace.exp ((t : ℂ) • Y))ᴴ (G p)) := by
    funext t
    ext q
    simp [vmAct_apply]
  rw [hfun]
  refine h3.congr_deriv ?_
  ext q
  simp [vmGen_apply, h1, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_add_distrib, add_smul, ite_smul,
    Finset.sum_ite_eq', mul_ite, ite_mul]
  abel
end GlobalTheory.SphJet
