-- Prove2me | solution 1 for GlobalTheory.SphJet.PsEquivar.eventually_fderiv_ps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:30.226786+00:00
-- url     : https://prove2.me/submissions/6602f347-9c94-40df-9385-438aa2378212

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOne
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Definitions.hex_c1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiComplexifiedKEquivariance
import Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFunctionEquivalence
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_81.hex_c9.Thm_GlobalTheory_Dec_Equivar_psEquiv
import Theorems.hex_8d.hex_e0.Thm_GlobalTheory_Dec_Local_eventually_differentiableAt_tau
import Theorems.hex_dd.hex_39.Thm_GlobalTheory_Dec_Local_eventually_ps_mul
import Theorems.hex_eb.hex_64.Thm_GlobalTheory_Dec_Local_prJ_of_comm
import Theorems.hex_c6.hex_88.Thm_GlobalTheory_Dec_Local_prJ_one
import Theorems.hex_d4.hex_e8.Thm_GlobalTheory_Dec_psBasic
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
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.PsEquivar
open GlobalTheory.Dec.Local
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}
namespace GlobalTheory.SphJet.PsEquivar
theorem _root_.solution (hl : IsHCParam lam) (hτ : IsTau ε (lowK ε lam) τ w)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y * Jm ε = Jm ε * Y) :
    ∀ᶠ z in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ),
      fderiv ℂ (ps ε lam τ w) z (z * Y) = ps ε lam τ w z * fderiv ℂ (fun y => τ (prJ ε y)) 1 Y ∧
      fderiv ℂ (ps ε lam τ w) z (Y * z) = fderiv ℂ (fun y => τ (prJ ε y)) 1 Y * ps ε lam τ w z := by
  have hf1 : HasFDerivAt (fun y => τ (prJ ε y)) (fderiv ℂ (fun y => τ (prJ ε y)) 1) 1 :=
    (eventually_differentiableAt_tau hτ).self_of_nhds.hasFDerivAt
  have hτ1 : τ 1 = 1 := hτ.2.1.1
  have hc : HasDerivAt (fun t : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) + t • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Y).const_add (1 : Matrix (Fin n) (Fin n) ℂ)
  have hcJ : ∀ t : ℂ, prJ ε (1 + t • Y) = 1 + t • Y := fun t =>
    prJ_of_comm (by rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hY])
  have hτc : HasDerivAt (fun t : ℂ => τ (prJ ε (1 + t • Y))) (fderiv ℂ (fun y => τ (prJ ε y)) 1 Y) 0 :=
    hf1.comp_hasDerivAt_of_eq 0 hc (by simp)
  obtain ⟨hUo, hU1, hUd, -⟩ := psBasic n ε lam W τ w hl hτ
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).symm.toLinearMap
  have hdiff : ∀ᶠ z in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), DifferentiableAt ℂ (ps ε lam τ w) z := by
    have hm : L 1 ∈ {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε} := hU1 1 Matrix.PosDef.one
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds hm)] with z hz
    exact ((hUd (L z) hz).differentiableAt (hUo.mem_nhds hz)).comp z L.differentiableAt
  have hmul := eventually_ps_mul psBasic GlobalTheory.Dec.Equivar.psEquiv hl hτ
  have hR : ∀ᶠ p : Matrix (Fin n) (Fin n) ℂ × ℂ in 𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ), (0 : ℂ)),
      ps ε lam τ w (p.1 * (1 + p.2 • Y)) = ps ε lam τ w p.1 * τ (prJ ε (1 + p.2 • Y)) := by
    have hcont : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × ℂ =>
        (((1 : Matrix (Fin n) (Fin n) ℂ), p.1), ((1 : Matrix (Fin n) (Fin n) ℂ) + p.2 • Y,
          (1 : Matrix (Fin n) (Fin n) ℂ)))) := by fun_prop
    have ht := hcont.tendsto ((1 : Matrix (Fin n) (Fin n) ℂ), (0 : ℂ))
    simp only [zero_smul, add_zero] at ht
    filter_upwards [ht.eventually hmul] with p hp
    have key := sub_eq_zero.mp hp
    simp only [prJ_one, hτ1, one_mul, mul_one] at key
    calc ps ε lam τ w (p.1 * (1 + p.2 • Y)) = ps ε lam τ w (p.1 * prJ ε (1 + p.2 • Y)) := by rw [hcJ]
      _ = _ := key
  have hL : ∀ᶠ p : Matrix (Fin n) (Fin n) ℂ × ℂ in 𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ), (0 : ℂ)),
      ps ε lam τ w ((1 + p.2 • Y) * p.1) = τ (prJ ε (1 + p.2 • Y)) * ps ε lam τ w p.1 := by
    have hcont : Continuous (fun p : Matrix (Fin n) (Fin n) ℂ × ℂ =>
        (((1 : Matrix (Fin n) (Fin n) ℂ) + p.2 • Y, (1 : Matrix (Fin n) (Fin n) ℂ)),
          ((1 : Matrix (Fin n) (Fin n) ℂ), p.1))) := by fun_prop
    have ht := hcont.tendsto ((1 : Matrix (Fin n) (Fin n) ℂ), (0 : ℂ))
    simp only [zero_smul, add_zero] at ht
    filter_upwards [ht.eventually hmul] with p hp
    have key := sub_eq_zero.mp hp
    simp only [prJ_one, hτ1, one_mul, mul_one] at key
    calc ps ε lam τ w ((1 + p.2 • Y) * p.1) = ps ε lam τ w (prJ ε (1 + p.2 • Y) * p.1) := by rw [hcJ]
      _ = _ := key
  rw [nhds_prod_eq] at hR hL
  filter_upwards [hdiff, hR.curry, hL.curry] with z hz hRz hLz
  have hps := hz.hasFDerivAt
  constructor
  · have h1 : HasDerivAt (fun t : ℂ => ps ε lam τ w (z * (1 + t • Y)))
        (fderiv ℂ (ps ε lam τ w) z (z * Y)) 0 :=
      hps.comp_hasDerivAt_of_eq 0 (hc.const_mul z) (by simp)
    have h2 : HasDerivAt (fun t : ℂ => ps ε lam τ w z * τ (prJ ε (1 + t • Y)))
        (ps ε lam τ w z * fderiv ℂ (fun y => τ (prJ ε y)) 1 Y) 0 := hτc.const_mul _
    exact h1.unique (h2.congr_of_eventuallyEq hRz)
  · have h1 : HasDerivAt (fun t : ℂ => ps ε lam τ w ((1 + t • Y) * z))
        (fderiv ℂ (ps ε lam τ w) z (Y * z)) 0 :=
      hps.comp_hasDerivAt_of_eq 0 (hc.mul_const z) (by simp)
    have h2 : HasDerivAt (fun t : ℂ => τ (prJ ε (1 + t • Y)) * ps ε lam τ w z)
        (fderiv ℂ (fun y => τ (prJ ε y)) 1 Y * ps ε lam τ w z) 0 := hτc.mul_const _
    exact h1.unique (h2.congr_of_eventuallyEq hLz)
end GlobalTheory.SphJet.PsEquivar
