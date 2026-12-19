-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.pr_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:53:32.183475+00:00
-- url     : https://prove2.me/submissions/a39515ee-f08c-4d0b-9f9b-8b4f56cc1102

import Definitions.hex_6d.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrIrr
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_AbLaw_CechOne_exists_extend
import Theorems.hex_14.hex_3e.Thm_GlobalTheory_AdelicU_IsRestrictedProd_isMulRightInvariant
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_19.hex_13.Thm_GlobalTheory_CompanionTheory_ConstTerm_continuous_of_isOpen_stab
import Theorems.hex_85.hex_a3.Thm_GlobalTheory_CompanionTheory_CuspTransfer_exists_extend
import Theorems.hex_ec.hex_fd.Thm_GlobalTheory_ContinuousRepresentationCoefficients_isContRep_sub
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_9d.hex_c7.Thm_GlobalTheory_CovolGL_isMulRightInvariant
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_6f.hex_52.Thm_GlobalTheory_CuspRep_CuspidalL2GL_memL2_of_isAutForm
import Theorems.hex_cb.hex_7e.Thm_GlobalTheory_CuspRep_LocEx_isContRep_sub
import Theorems.hex_55.hex_6d.Thm_GlobalTheory_CuspRep_LocEx_orbSpan_stable
import Theorems.hex_78.hex_3b.Thm_GlobalTheory_Cusp_Cocompact_isMulRightInvariant
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FamIntAt_exists_extend
import Theorems.hex_c5.hex_2c.Thm_GlobalTheory_FiltrationEquivalenceRelation_Hw_sub
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_FinWeilO_exists_extend
import Theorems.hex_94.hex_09.Thm_GlobalTheory_FockEmbExp_smul_mem
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5d.hex_7d.Thm_GlobalTheory_HCChar_IsCartanSub_isMulRightInvariant
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_6b.hex_fb.Thm_GlobalTheory_HeckeConj_exists_type
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ff.hex_fd.Thm_GlobalTheory_HermGauss_exists_orth
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f7.hex_aa.Thm_GlobalTheory_JointHarm_exists_orth
import Theorems.hex_8e.hex_59.Thm_GlobalTheory_LatVecPair_exists_extend
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_9c.hex_71.Thm_GlobalTheory_NormSum_VacMove_MI_sub
import Theorems.hex_78.hex_31.Thm_GlobalTheory_PosTrace_exists_adj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_RealWeil_exists_extend
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_RestrMeas_IsHaarProd_isMulRightInvariant
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_5a.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_exists_extend
import Theorems.hex_84.hex_20.Thm_GlobalTheory_SphJet_JetRel_sub
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_83.hex_14.Thm_GlobalTheory_UpqHaarRight_isMulRightInvariant
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7f.hex_c1.Thm_GroundTheory_PAdicHodge_finiteDimensional_of_le
import Theorems.hex_a6.hex_a5.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_toL2__injective_4ed8dfd5c677
import Theorems.hex_bf.hex_bf.Thm_PositivityTheory_Rg_HF_GL_automorphicFormsFiniteGL
import Theorems.hex_6d.hex_d6.Thm_PositivityTheory_Rg_Rs_PrAdm_admissible_span_le
import Theorems.hex_73.hex_44.Thm_PositivityTheory_Rg_Rs_PrAdm_exists_orth
import Theorems.hex_e4.hex_b9.Thm_PositivityTheory_Rg_Rs_PrAdm_exists_type
import Theorems.hex_b5.hex_5f.Thm_PositivityTheory_Rg_Rs_PrAdm_finiteDimensional_admissible_isotypic
import Theorems.hex_f3.hex_91.Thm_PositivityTheory_Rg_Rs_PrAdm_orth_unique
import Theorems.hex_c7.hex_7b.Thm_PositivityTheory_Rg_Rs_PrIrr_exists_irr
import Theorems.hex_a6.hex_94.Thm_PositivityTheory_Rg_Rs_PrSt_exists_adj
import Theorems.hex_37.hex_4e.Thm_PositivityTheory_Rg_Rs_PrSt_isStable_square_integrable_forms
import Theorems.hex_d6.hex_c9.Thm_PositivityTheory_Rg_Rs_PrSt_mem_square_integrable_forms
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth
  GlobalTheory.LevelTypeProj GlobalTheory.PRep GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs.PrAdm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : Pr := by
  intro E _ _ _ N
  have hF := PositivityTheory.Rg.HF.GL.automorphicFormsFiniteGL
  have hW : IsStable (A2 E N) := PrSt.isStable_square_integrable_forms hF
  refine ⟨hW, fun ψ hψ hψ0 => ?_⟩
  let μ : Measure (GA E N) := Measure.haar
  have : μ.IsMulRightInvariant := GlobalTheory.CovolGL.isMulRightInvariant E N μ
  have hA : ∀ φ ∈ A2 E N, IsAutForm φ := fun φ hφ => (PrSt.mem_square_integrable_forms hφ).1
  have h : ∀ φ ∈ A2 E N, MemL2Quotient (latticeGL E N) μ φ.1 := fun φ hφ =>
    memL2_of_isAutForm (PrSt.mem_square_integrable_forms hφ).1 (PrSt.mem_square_integrable_forms hφ).2
  have hF2 := toL2ₗ_injective h fun φ hφ => ContAut.continuous_of_isOpen_stab E N φ (hA φ hφ).level
  have hinj : ∀ x ∈ A2 E N, cls h x = 0 → x = 0 := fun x hx e => by
    rw [cls_mk h hx] at e
    exact congrArg Subtype.val (hF2 (e.trans (map_zero _).symm))
  have hadj := fun o => PrSt.exists_adj h hW hA o
  obtain ⟨V, hVst, hVA, hV0, hirr, v, hvV, hvψ⟩ := PrIrr.exists_irr h hW hA hinj hadj hψ hψ0
  have hVW : V ≤ A2 E N := hVA.trans (admissible_span_le _ ψ)
  have hexist : ∀ χ ∈ A2 E N, ∃ v ∈ V, ∀ w ∈ V, inner ℂ (cls h (χ - v)) (cls h w) = 0 := by
    intro χ hχ
    obtain ⟨L, hLo, hLc, hχT⟩ := exists_type (hA χ hχ)
    have : FiniteDimensional ℂ (orbSpan χ) := (hA χ hχ).kfin
    have hρ := isContRep_sub (orbSpan χ) (orbSpan_stable χ)
    have : FiniteDimensional ℂ (V ⊓ typePart L (sub (cptRep E N) (orbSpan χ) (orbSpan_stable χ)) :
        Submodule ℂ (Sm E N)) :=
      have := finiteDimensional_admissible_isotypic hA (hA ψ hψ) hLo _ hρ
      Submodule.finiteDimensional_of_le (inf_le_inf_right _ hVA)
    obtain ⟨v, hv, hv'⟩ := exists_orth h hW hA hinj hVst hVW hχ hLo hLc _ hρ hχT
    exact ⟨v, hv.1, hv'⟩
  choose! P hPV hP using hexist
  let pW : A2 E N →ₗ[ℂ] Sm E N :=
    { toFun := fun χ => P χ.1
      map_add' := fun x y => by
        refine orth_unique h hinj hVW ((A2 E N).add_mem x.2 y.2) (hPV _ ((A2 E N).add_mem x.2 y.2))
          (V.add_mem (hPV _ x.2) (hPV _ y.2)) (hP _ ((A2 E N).add_mem x.2 y.2)) fun w hw => ?_
        have e : x.1 + y.1 - (P x.1 + P y.1) = (x.1 - P x.1) + (y.1 - P y.1) := by abel
        change inner ℂ (cls h (x.1 + y.1 - (P x.1 + P y.1))) (cls h w) = 0
        rw [e, cls_add h ((A2 E N).sub_mem x.2 (hVW (hPV _ x.2))) ((A2 E N).sub_mem y.2 (hVW (hPV _ y.2))),
          inner_add_left, hP _ x.2 w hw, hP _ y.2 w hw, add_zero]
      map_smul' := fun c x => by
        refine orth_unique h hinj hVW ((A2 E N).smul_mem c x.2) (hPV _ ((A2 E N).smul_mem c x.2))
          (V.smul_mem c (hPV _ x.2)) (hP _ ((A2 E N).smul_mem c x.2)) fun w hw => ?_
        have e : c • x.1 - c • P x.1 = c • (x.1 - P x.1) := (smul_sub c _ _).symm
        change inner ℂ (cls h (c • x.1 - (RingHom.id ℂ) c • P x.1)) (cls h w) = 0
        rw [RingHom.id_apply, e, cls_smul h c ((A2 E N).sub_mem x.2 (hVW (hPV _ x.2))), inner_smul_left,
          hP _ x.2 w hw, mul_zero] }
  obtain ⟨p, hp⟩ := LinearMap.exists_extend pW
  have hpW : ∀ χ ∈ A2 E N, p χ = P χ := fun χ hχ => LinearMap.congr_fun hp ⟨χ, hχ⟩
  refine ⟨V, p, ⟨fun φ hφ => hA φ (hVW hφ), fun φ hφ => (PrSt.mem_square_integrable_forms (hVW hφ)).2, hVst, hV0, hirr⟩,
    fun χ hχ => by rw [hpW χ hχ]; exact hPV χ hχ, fun o χ hχ => ?_, ?_⟩
  · rw [hpW _ (hW o χ hχ), hpW χ hχ]
    refine orth_unique h hinj hVW (hW o χ hχ) (hPV _ (hW o χ hχ)) (hVst o _ (hPV χ hχ)) (hP _ (hW o χ hχ))
      fun w hw => ?_
    obtain ⟨B, hB, hadjB⟩ := hadj o
    rw [← map_sub, hadjB _ ((A2 E N).sub_mem hχ (hVW (hPV χ hχ))) w (hVW hw)]
    exact hP χ hχ _ (hB V hVst w hw)
  · rw [hpW ψ hψ]
    intro e
    have := hP ψ hψ v hvV
    rw [e, sub_zero] at this
    exact hvψ this
end PositivityTheory.Rg.Rs
