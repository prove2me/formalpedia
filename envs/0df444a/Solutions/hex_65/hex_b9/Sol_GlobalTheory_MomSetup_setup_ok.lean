-- Prove2me | solution 1 for GlobalTheory.MomSetup.setup_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:44.133431+00:00
-- url     : https://prove2.me/submissions/1b24bc4f-739e-44a0-83fd-5fc13dbeba82

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAnalyticSetupPeriodLatticePair
import Theorems.hex_81.hex_7c.Thm_GlobalTheory_MomSetup_hf_coord
import Theorems.hex_68.hex_f7.Thm_GlobalTheory_MomSetup_mem_setup
import Theorems.hex_26.hex_49.Thm_GlobalTheory_MomSetup_coord_mem_setup
import Theorems.hex_54.hex_46.Thm_GlobalTheory_MomSetup_La_smulK
import Theorems.hex_e4.hex_26.Thm_GlobalTheory_MomSetup_sqrt_ne
import Theorems.hex_68.hex_01.Thm_GlobalTheory_MomSetup_area_pos
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_fullLat
import Theorems.hex_27.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_herm
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_68.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_self_dual_lattice
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord
import Theorems.hex_a2.hex_3b.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_area_pos
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b5.hex_48.Thm_GlobalTheory_FourthRootStd_delta_ne_zero
import Theorems.hex_5b.hex_c5.Thm_GlobalTheory_MomDict_main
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomSetup
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace GlobalTheory.MomSetup
theorem _root_.solution (B : Base D cc δ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (hA : admitted D N N' L L') : (setup D cc δ N N' L L').Ok := by
  have h0 : δ ≠ 0 := GlobalTheory.FourthRootStd.delta_ne_zero B
  obtain ⟨hdp, hd16, hOK, -, -⟩ := GlobalTheory.MomDict.main D
  obtain ⟨hdisc, hspan⟩ := FL.fullLat D L L' hA cc hcc δ h0
  have hI := hermitian_form_integral_values D cc hcc δ hδ h0 N N' L L' hA
  have hf' : ∀ u v : Fin (gDim D N N') → ℂ, JMB.hf (setup D cc δ N N' L L').Hm u v
      = Hf D (tor0 D cc δ) ((coord D N N').symm u) ((coord D N N').symm v) := by
    intro u v
    have := hf_coord (N := N) (N' := N') (tor0 D cc δ) ((coord D N N').symm u) ((coord D N N').symm v)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  refine ⟨hdp, hd16, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hpos := area_pos hcc h0
    have ha : (0 : ℂ) < ((area (lamOf D cc δ) : ℂ))⁻¹ := by
      rw [← Complex.ofReal_inv]; exact Complex.zero_lt_real.mpr (inv_pos.mpr hpos)
    exact Matrix.PosDef.one.smul ha
  ·
    have hc : Continuous fun y : (setup D cc δ N N' L L').La =>
        (⟨(coord D N N').symm y, y.2⟩ : La D (tor0 D cc δ) L L') :=
      Continuous.subtype_mk ((coord D N N').symm.continuous.comp continuous_subtype_val) _
    refine DiscreteTopology.of_continuous_injective hc ?_
    intro y y' h
    apply Subtype.ext
    have := congrArg Subtype.val h
    exact (coord D N N').symm.injective this
  ·
    set f : VC D N N' →ₗ[ℝ] (Fin (gDim D N N') → ℂ) :=
      (coord D N N').toLinearEquiv.toLinearMap.restrictScalars ℝ
    have hset : ((setup D cc δ N N' L L').La : Set (Fin (gDim D N N') → ℂ))
        = f '' (La D (tor0 D cc δ) L L' : Set (VC D N N')) := by
      ext y
      constructor
      · intro hy
        exact ⟨(coord D N N').symm y, hy, by simp [f]⟩
      · rintro ⟨x, hx, rfl⟩
        show (coord D N N').symm (coord D N N' x) ∈ La D (tor0 D cc δ) L L'
        simpa using hx
    rw [hset, Submodule.span_image, hspan, Submodule.map_top, LinearMap.range_eq_top]
    intro y
    exact ⟨(coord D N N').symm y, by simp [f]⟩
  ·
    intro x hx
    obtain ⟨o, ho⟩ := (hOK (GlobalTheory.MomOne.wK D.host.d)).1 ⟨0, 1, by simp⟩
    have hw : JMB.w0 D.host.d = GlobalTheory.MomOne.wK D.host.d := rfl
    show (coord D N N').symm (JMB.w0 D.host.d • x) ∈ La D (tor0 D cc δ) L L'
    rw [map_smul, hw, ho]
    exact La_smulK o hx
  ·
    intro x hx y hy
    obtain ⟨a, b, hab, he⟩ := hI _ ((mem_setup x).1 hx) _ ((mem_setup y).1 hy)
    obtain ⟨r, hr⟩ := hab
    show ((Real.sqrt (D.host.d : ℝ) / 2 : ℝ) : ℂ) * JMB.hf (setup D cc δ N N' L L').Hm x y ∈ JMB.OK D.host.d
    rw [hf', he]
    refine ⟨r, b, ?_⟩
    have hs := sqrt_ne (D := D)
    have ha : (a : ℂ) = 2 * r + b := by
      have : a = 2 * r + b := by omega
      exact_mod_cast this
    simp only [JMB.w0, JMB.rtd]
    push_cast
    rw [ha]
    field_simp
    ring
  ·
    intro y hy
    show (coord D N N').symm y ∈ La D (tor0 D cc δ) L L'
    refine self_dual_lattice D cc hcc δ hδ h0 N N' L L' hA _ fun y' hy' => ?_
    obtain ⟨k, hk⟩ := hy (coord D N N' y') ((coord_mem_setup y').2 hy')
    refine ⟨-k, ?_⟩
    rw [hf', ContinuousLinearEquiv.symm_apply_apply] at hk
    rw [IO.Hf_herm (tor0 D cc δ) y' ((coord D N N').symm y), Complex.conj_im, hk]
    push_cast; ring
end GlobalTheory.MomSetup
