-- Prove2me | solution 1 for GlobalTheory.HolDict.HolOf.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:18:26.26173+00:00
-- url     : https://prove2.me/submissions/4395b091-adb7-4f40-a227-e2f621966472

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagOfUpTOfPreserves
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeOfSmoothBorelKilled
import Theorems.hex_41.hex_c0.Thm_GlobalTheory_HolDict_HolOf_herm_of_orth
import Theorems.hex_20.hex_38.Thm_GlobalTheory_HolDict_HolOf_re_mem
import Theorems.hex_a0.hex_c9.Thm_GlobalTheory_HolDict_HolOf_im_mem
import Theorems.hex_28.hex_79.Thm_GlobalTheory_HolDict_HolOf_complex_linear
import Theorems.hex_b1.hex_25.Thm_GlobalTheory_HolDict_HolOf_uh_mul
import Theorems.hex_14.hex_e0.Thm_GlobalTheory_HolDict_HolOf_uh_unit
import Theorems.hex_ae.hex_32.Thm_GlobalTheory_HolDict_HolOf_exp_mem
import Theorems.hex_2e.hex_f3.Thm_GlobalTheory_HolDict_HolOf_hasDerivAt_exp_entry
import Theorems.hex_98.hex_ab.Thm_GlobalTheory_HolDict_HolOf_upT_mul
import Theorems.hex_d3.hex_50.Thm_GlobalTheory_HolDict_HolOf_upT_one
import Theorems.hex_66.hex_93.Thm_GlobalTheory_HolDict_HolOf_chi_mul
import Theorems.hex_99.hex_d2.Thm_GlobalTheory_HolDict_HolOf_chi_mulSingle
import Theorems.hex_2e.hex_e8.Thm_GlobalTheory_HolDict_HolOf_curve_deriv
import Theorems.hex_8e.hex_f9.Thm_GlobalTheory_HolDict_HolOf_chi_deriv
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ef.hex_12.Thm_Formalism_L2_NCov_chi_mul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8b.hex_1c.Thm_GlobalTheory_HolDict_TorusLaw_units_of_orth
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolOf
open TorusLaw
variable {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Hm : ι → Mt n} {q : ι → ℕ} {x₀ : ι → Mt n} {w : ι → Fin n → ℤ}
namespace GlobalTheory.HolDict.HolOf
theorem _root_.solution (h : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) {f : (ι → Mt n) → ℂ} (hk : KilledFn Hm x₀ w f)
    {P : (ι → Fin n → Fin n → ℂ) → ℂ}
    (hP : ∀ u ∈ UG Hm, ∀ b : ι → Mt n, (∀ τ, UpT (b τ)) → P (co (u * x₀ * b)) = chi w b * f u)
    {u : ι → Mt n} (hu : u ∈ UG Hm) {b : ι → Mt n} (hb : ∀ τ, UpT (b τ))
    (hd : DifferentiableAt ℝ P (co (u * x₀ * b))) : DifferentiableAt ℂ P (co (u * x₀ * b)) := by
  set D := fderiv ℝ P (co (u * x₀ * b)) with hD
  have hcurve : ∀ τ (c : ℝ → Mt n) (Z : Mt n), c 0 = 1 → (∀ i j, HasDerivAt (fun t => c t i j) (Z i j) 0) →
      HasDerivAt (fun t => P (co (u * Pi.mulSingle τ (c t) * (x₀ * b)))) (D (co (Pi.single τ (u τ * Z * (x₀ * b) τ)))) 0 := by
    intro τ c Z h0 hc
    have h1 : HasFDerivAt P D (co (u * Pi.mulSingle τ (c 0) * (x₀ * b))) := by
      rw [h0, Pi.mulSingle_one, mul_one, ← mul_assoc]
      exact hd.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) (curve_deriv u (x₀ * b) τ c Z hc)
  have hsingle : ∀ τ (z : ℂ) (v : Mt n), D (co (Pi.single τ (z • v))) = z * D (co (Pi.single τ v)) := by
    intro τ
    obtain ⟨hx, hH⟩ := units_of_orth (h τ)
    let L : Mt n →ₗ[ℝ] ℂ :=
      { toFun := fun Z => D (co (Pi.single τ (u τ * Z * (x₀ * b) τ)))
        map_add' := fun Z Z' => by
          rw [← map_add, Matrix.mul_add, Matrix.add_mul, Pi.single_add]; rfl
        map_smul' := fun r Z => by
          rw [← map_smul, Matrix.mul_smul, Matrix.smul_mul, Pi.single_smul]; rfl }
    have hL : ∀ X ∈ lieH (Hm τ), L X = chi w b * der τ X f u := by
      intro X hX
      have h1 := hcurve τ (fun t => NormedSpace.exp (t • X)) X (by simp) (hasDerivAt_exp_entry X)
      have e : (fun t : ℝ => P (co (u * Pi.mulSingle τ (NormedSpace.exp (t • X)) * (x₀ * b)))) =
          fun t : ℝ => chi w b * f (u * Pi.mulSingle τ (NormedSpace.exp (t • X))) := by
        funext t
        rw [← mul_assoc]
        refine hP _ (fun ρ => uh_mul (hu ρ) ?_) b hb
        by_cases hρ : ρ = τ
        · subst hρ
          rw [Pi.mulSingle_eq_same]
          exact exp_mem hH hX t
        · rw [Pi.mulSingle_eq_of_ne hρ]
          simp [Formalism.QuantumDeterminants.UH]
      rw [e] at h1
      unfold der
      rw [← deriv_const_mul_field]
      exact h1.deriv.symm
    have hlin := complex_linear (h τ) L (fun a => chi w b * ((w τ a : ℂ) * f u)) ?_ ?_
    · intro z v
      have hu' := uh_unit hH (hu τ)
      have hxb : IsUnit ((x₀ * b) τ).det := by
        rw [Pi.mul_apply, det_mul]; exact hx.mul (hb τ).1.isUnit
      have e : ∀ v : Mt n, D (co (Pi.single τ v)) = L ((u τ)⁻¹ * v * ((x₀ * b) τ)⁻¹) := by
        intro v
        change _ = D _
        rw [← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hxb, mul_nonsing_inv_cancel_left _ _ hu']
      rw [e, e, ← hlin, Matrix.mul_smul, Matrix.smul_mul]
    · intro a c hac Z hZ
      have h1 := hk τ a c hac u hu
      rw [← hZ] at h1
      unfold derC at h1
      rw [hL _ (re_mem (herm_of_orth (h τ)) hH Z), hL _ (im_mem (herm_of_orth (h τ)) hH Z)]
      split_ifs at h1 ⊢
      · rw [← h1]; ring
      · linear_combination chi w b * h1
    · intro B hB
      have h1 := hcurve τ (fun t => 1 + t • (x₀ τ * B * (x₀ τ)⁻¹)) (x₀ τ * B * (x₀ τ)⁻¹) (by simp) (fun i j => by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((x₀ τ * B * (x₀ τ)⁻¹) i j)).const_add ((1 : Mt n) i j))
      have h2 := ((chi_deriv (w τ) B).mul_const (chi w b)).mul_const (f u)
      have hev : ∀ᶠ t : ℝ in nhds 0, (1 + t • B).det ≠ 0 := by
        have hc : Continuous fun t : ℝ => (1 + t • B).det := by fun_prop
        exact hc.continuousAt.eventually_ne (by simp)
      have h3 : (fun t : ℝ => P (co (u * Pi.mulSingle τ (1 + t • (x₀ τ * B * (x₀ τ)⁻¹)) * (x₀ * b)))) =ᶠ[nhds 0]
          fun t : ℝ => (∏ a, (1 + t • B) a a ^ w τ a) * chi w b * f u := by
        filter_upwards [hev] with t ht
        have hT : ∀ ρ, UpT ((Pi.mulSingle τ (1 + t • B) : ι → Mt n) ρ) := by
          intro ρ
          by_cases hρ : ρ = τ
          · subst hρ
            rw [Pi.mulSingle_eq_same]
            exact ⟨ht, fun a c hc => by simp [hB a c hc, one_apply_ne hc.ne']⟩
          · rw [Pi.mulSingle_eq_of_ne hρ]; exact upT_one
        have e : u * Pi.mulSingle τ (1 + t • (x₀ τ * B * (x₀ τ)⁻¹)) * (x₀ * b) =
            u * x₀ * fun ρ => (Pi.mulSingle τ (1 + t • B) : ι → Mt n) ρ * b ρ := by
          funext ρ
          simp only [Pi.mul_apply]
          by_cases hρ : ρ = τ
          · subst hρ
            simp only [Pi.mulSingle_eq_same, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, nonsing_inv_mul_cancel_left _ _ hx]
          · simp only [Pi.mulSingle_eq_of_ne hρ, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
        rw [e, hP u hu _ (fun ρ => upT_mul (hT ρ) (hb ρ)), chi_mul w hT hb, chi_mulSingle]
      have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
      change D _ = _
      rw [h4, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
  have hsm : ∀ (z : ℂ) v, D (z • v) = z • D v := by
    intro z v
    induction v using Pi.single_induction with
    | zero => simp
    | add v v' h1 h2 => rw [smul_add, map_add, map_add, h1, h2, smul_add]
    | single τ v =>
      rw [← Pi.single_smul]
      exact hsingle τ z v
  let D' : (ι → Fin n → Fin n → ℂ) →L[ℂ] ℂ := ⟨⟨⟨D, D.map_add⟩, hsm⟩, D.continuous⟩
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := D') hd.hasFDerivAt (by ext; rfl)).differentiableAt
end GlobalTheory.HolDict.HolOf
