-- Prove2me | solution 1 for GlobalTheory.SWQ.Model.exists_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:53:26.647548+00:00
-- url     : https://prove2.me/submissions/1481d3e6-7ced-423d-9912-70892d8b0796

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlace
import Definitions.hex_07.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdeles
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyReal
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_SWQ_Model_null_of_finite_curve
import Theorems.hex_6c.hex_cc.Thm_GlobalTheory_SWQ_Model_qd_smul
import Theorems.hex_5f.hex_d8.Thm_GlobalTheory_SWQ_Model_qd_add
import Theorems.hex_fd.hex_2b.Thm_GlobalTheory_SWQ_Model_Bd_single
import Theorems.hex_db.hex_c9.Thm_GlobalTheory_SWQ_Model_qd_single
import Theorems.hex_68.hex_4b.Thm_GlobalTheory_SWQ_Model_Bd_nondeg
import Theorems.hex_a3.hex_ce.Thm_GlobalTheory_SWQ_Model_continuous_qd
import Theorems.hex_f9.hex_48.Thm_GlobalTheory_SWQ_Model_continuous_Bd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_89.hex_08.Thm_GlobalTheory_GaugeEx_CharLoc_char_local
import Theorems.hex_d6.hex_77.Thm_GlobalTheory_GaugeEx_FibExist_exists_fibreFamily
import Theorems.hex_41.hex_86.Thm_GlobalTheory_GaugeEx_FibExist_finite_quadratic_zeros
import Theorems.hex_21.hex_d8.Thm_GlobalTheory_GaugeEx_FibExist_isUnit_ainf_iff
import Theorems.hex_73.hex_5a.Thm_GlobalTheory_GaugeEx_FibExist_null_of_finite_curve
import Theorems.hex_1e.hex_ee.Thm_GlobalTheory_GaugeEx_SdInf_existsUnique_of_equiv
import Theorems.hex_65.hex_a4.Thm_GlobalTheory_GaugeEx_SdInf_exists_equiv_Ainf
import Theorems.hex_3c.hex_bf.Thm_GlobalTheory_GaugeEx_SdInf_exists_log_char
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_GaugeEx_nice_ainf_fv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
import Theorems.hex_a9.hex_cb.Thm_UpperTheory_Reformulated_B_Yzb9_existsUnique_of_equiv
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.Model
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SWQ.Model
theorem _root_.solution (ψ : AddChar (AF F) ℂ) [IsTotallyReal F] (hψ : IsCharAF F ψ) (a : Fin N → F)
    (ha : ∀ l, a l ≠ 0) (hN : 0 < N) :
    ∃ (μ : Measure (Fin N → Ainf F)) (ν : Measure (Ainf F)) (f : Ainf F → Measure (Fin N → Ainf F)),
      SelfDual μ (fun x y => psiInf F ψ (Bd (Ainf F) a x y)) ∧ SdR (Ainf F) (psiInf F ψ) ν ∧
      IsFibreFamily μ (qd (Ainf F) a) id Set.univ ν {c : Ainf F | ∀ w, c w ≠ 0} f := by
  classical
  have hnd := (CharLoc.char_local F ψ hψ).2.2
  obtain ⟨A, hA, hA'⟩ := SdInf.exists_equiv_Ainf F
  have hpc : Continuous (psiInf F ψ) := hψ.1.comp (continuous_id.prodMk continuous_const)
  obtain ⟨L₀, hL₀c, hL₀a, hL₀⟩ := SdInf.exists_log_char (fun u => psiInf F ψ (A.symm u)) (hpc.comp hA')
    (fun u => hψ.2.1 _) (fun u v => by
      simp only [psiInf, map_add, ← AddChar.map_add_eq_mul]
      congr 1
      exact Prod.ext rfl (add_zero _).symm)
  let L : Ainf F → ℝ := fun x => L₀ (A x)
  have hLc : Continuous L := hL₀c.comp hA
  have hLa : ∀ x y, L (x + y) = L x + L y := fun x y => by simp only [L, map_add, hL₀a]
  have hL : ∀ x, psiInf F ψ x = Complex.exp (2 * Real.pi * Complex.I * ((L x : ℝ) : ℂ)) :=
    fun x => by simpa using hL₀ (A x)
  have hLn : ∀ x, (∀ y, L (x * y) = 0) → x = 0 := fun x h => hnd x fun y => by simp [hL, h]
  obtain ⟨ν, hν, -⟩ := SdInf.existsUnique_of_equiv A hA hA' (fun s t => L (s * t))
    (fun x x' y => by rw [add_mul, hLa])
    (fun x y => by rw [mul_comm]) (fun y => hLc.comp (continuous_id.mul continuous_const)) hLn
  obtain ⟨μ, hμ, -⟩ := SdInf.existsUnique_of_equiv (V := Fin N → Ainf F)
    (AddEquiv.piCongrRight fun _ : Fin N => A)
    (show Continuous fun (X : Fin N → Ainf F) i => A (X i) by fun_prop)
    (show Continuous fun (X : Fin N → InfinitePlace F → ℝ) i => A.symm (X i) by fun_prop)
    (fun X Y => L (Bd (Ainf F) a X Y))
    (fun X X' Y => by rw [Bd_add, hLa]) (fun X Y => by rw [Bd_symm])
    (fun Y => hLc.comp (continuous_Bd _ a Y))
    (fun X h => Bd_nondeg _ a ha X fun Y => hLn _ fun t => by
      rw [mul_comm, Bd_symm, ← Bd_smul, Bd_symm]; exact h _)
  haveI := hμ.1
  haveI := hν.1
  have e : {c : Ainf F | ∀ w, c w ≠ 0} = {c | IsUnit c} := by
    ext c; exact (FibExist.isUnit_ainf_iff c).symm
  have hq := continuous_qd (Ainf F) a
  obtain ⟨f, hf⟩ := FibExist.exists_fibreFamily (nice_ainf_fv F).1 μ ν (qd (Ainf F) a) hq (qd_smul _ a) (by
    simp only [FibExist.isUnit_ainf_iff]
    refine ae_all_iff.2 fun w => ?_
    have hw : w.IsReal := IsTotallyReal.isReal w
    let l : Fin N := ⟨0, hN⟩
    let i := (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm
    let j : ℝ → Ainf F := fun t => Pi.single (M := fun w : InfinitePlace F => w.Completion) w (i t)
    have hj : Continuous j := (continuous_single (A := fun w : InfinitePlace F => w.Completion) w).comp
      i.continuous
    have hev : Continuous fun c : Ainf F => c w := continuous_apply w
    rw [ae_iff]
    simp only [ne_eq, not_not]
    refine FibExist.null_of_finite_curve μ (isClosed_eq (hev.comp hq) continuous_const).measurableSet
      (L := fun t => Pi.single l (j t)) ((continuous_single l).comp hj) fun x => ?_
    have ha' : algebraMap F w.Completion (a l) ≠ 0 := (map_ne_zero _).2 (ha l)
    refine ((FibExist.finite_quadratic_zeros ha' ((algebraMap F (Ainf F) (2 * a l) * x l) w)
      (qd (Ainf F) a x w)).preimage i.injective.injOn).subset fun t ht => ?_
    have h1 : qd (Ainf F) a (x + Pi.single l (j t)) w = 0 := ht
    have h3 : qd (Ainf F) a (x + Pi.single l (j t)) = algebraMap F (Ainf F) (a l) * j t ^ 2 +
        algebraMap F (Ainf F) (2 * a l) * x l * j t + qd (Ainf F) a x := by
      rw [qd_add, qd_single, Bd_single]; ring
    rw [h3] at h1
    have h2 : j t w = i t := Pi.single_eq_same _ _
    rw [Set.mem_preimage, Set.mem_setOf_eq, ← h2]
    exact h1)
  refine ⟨μ, ν, f, ?_, ?_, e ▸ hf⟩
  · simpa only [hL] using hμ
  · simpa only [SdR, hL] using hν
end GlobalTheory.SWQ.Model
