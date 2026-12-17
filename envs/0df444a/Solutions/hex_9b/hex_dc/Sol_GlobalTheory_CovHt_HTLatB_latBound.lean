-- Prove2me | solution 1 for GlobalTheory.CovHt.HTLatB.latBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:55:31.41825+00:00
-- url     : https://prove2.me/submissions/d76f9f2e-3e9d-4a6f-b28f-6b6655b033c0

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValVwProdLe
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_69.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeSpanStatement
import Definitions.hex_a4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicDiscriminantDualBasisBoundStatement
import Definitions.hex_a0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePointDualBasisStatement
import Definitions.hex_f5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBoundOfHeightPublished
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_89.hex_8a.Thm_GlobalTheory_CompHt_htChar_of_pointOver
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_a6.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_norm_p
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm
import Theorems.hex_ae.hex_fc.Thm_GlobalTheory_PadicComplexHost_norm_p
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e4.hex_eb.Thm_GlobalTheory_T_hodge_tate_lattice_span
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_T_hodge_tate_point_dual_basis
import Theorems.hex_b3.hex_01.Thm_GlobalTheory_T_padic_discriminant_dual_basis_bound
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_01.hex_a9.Thm_GlobalTheory_ZJ_GenericWt_one_le
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_cf.hex_61.Thm_ReciprocityTheory_PGsh_LHom_mul_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovHt GlobalTheory.CovTop
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.HTLatB
namespace GlobalTheory.CovHt.HTLatB
theorem _root_.solution : Hypotheses2 → GlobalTheory.CovHt.HTDiag.LatBound := by
  intro _ E _ _ _ _ H
  letI := H.starRing
  intro Dw l Xo c p _ _ T io y₀ hy k kO P ψ hP τ w hw hs a ha
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hHT : HTChar p (Valued.v : Valuation ℂ_[p] ℝ≥0) P.Gt :=
    htChar_of_pointOver E H Dw l Xo c p ℂ_[p] _ 𝓞_ℂ_[p] T io y₀ hy k kO P ψ hP
  set x : ℝ := (padicValNat p (discr E).natAbs : ℝ) / (Module.finrank ℚ E : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity

  obtain ⟨d, hd, hdw⟩ : ∃ d : ℂ_[p], (p : ℝ) ^ (-x) ≤ ‖d‖ ∧ d • w ∈ P.latT := by
    classical
    by_cases hτ : τ (H.rt : E) = H.rt0
    · obtain ⟨d, n, r, b, hd, hsum⟩ := GlobalTheory.T.padic_discriminant_dual_basis_bound E p (embAt c ℂ_[p] τ)
      refine ⟨d, hd, GlobalTheory.T.hodge_tate_point_dual_basis P _ d r b hsum ?_⟩
      unfold htLat at hw
      rw [if_pos hτ] at hw
      convert hw
    · refine ⟨1, ?_, ?_⟩
      · rw [norm_one]
        exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le (neg_nonpos.2 hx0)
      · unfold htLat at hw
        rw [if_neg hτ] at hw
        rw [one_smul]
        exact hw.1

  obtain ⟨c0, hc0⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (n := p - 1) (by have := hp.two_le; omega)
  have hpn : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hc0n : ‖c0‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    have h1 : ‖c0‖ ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← norm_pow, hc0, GlobalTheory.PadicComplexHost.norm_p]
    have h2 := Real.pow_rpow_inv_natCast (norm_nonneg c0) (n := p - 1) (by have := hp.two_le; omega)
    rw [h1, hpn, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at h2
    rw [one_div]
    exact h2.symm
  have hc0le : ‖c0‖ ≤ 1 := by
    rw [hc0n]
    refine Real.rpow_le_one_of_one_le_of_nonpos hp1.le (neg_nonpos.2 ?_)
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  let cO : 𝓞_ℂ_[p] := ⟨c0, (GlobalTheory.PadicComplexHost.mem_iff_norm p c0).2 hc0le⟩
  have hcO : (Valued.v : Valuation ℂ_[p] ℝ≥0) (algebraMap 𝓞_ℂ_[p] ℂ_[p] cO) ^ (p - 1) ≤
      (Valued.v : Valuation ℂ_[p] ℝ≥0) (p : ℂ_[p]) := by
    rw [← map_pow]
    exact le_of_eq (congrArg _ hc0)
  have hA := GlobalTheory.T.hodge_tate_lattice_span P hHT (embInt c P.integers τ) hdw (Submodule.smul_mem _ d hs) hcO

  have hcd : ‖a‖ ≤ ‖c0 * d‖ := by
    refine ha.trans ?_
    rw [norm_mul, hc0n, htEx, neg_add, Real.rpow_add (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hp1.le ?_) hd
    rw [← hx]
    linarith
  have hne : c0 * d ≠ 0 := by
    intro h0
    have : (p : ℝ) ^ (-x) ≤ 0 := by
      refine hd.trans (le_of_eq ?_)
      have h1 : ‖c0 * d‖ = 0 := by rw [h0, norm_zero]
      rw [norm_mul] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [hc0n] at h2
        exact absurd h2 (by positivity)
      · exact h2
    exact absurd this (not_le.2 (by positivity))
  have hs1 : ‖a / (c0 * d)‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ hcd (norm_nonneg _)
  let sO : 𝓞_ℂ_[p] := ⟨a / (c0 * d), (GlobalTheory.PadicComplexHost.mem_iff_norm p _).2 hs1⟩
  have key := (P.wRec (embInt c P.integers τ)).smul_mem sO hA
  have e : a • w = sO • (algebraMap 𝓞_ℂ_[p] ℂ_[p] cO • d • w) := by
    rw [← algebraMap_smul ℂ_[p] sO, smul_smul, smul_smul]
    congr 1
    change a = a / (c0 * d) * c0 * d
    rw [_root_.mul_assoc, div_mul_cancel₀ a hne]
  rw [e]
  exact key
end GlobalTheory.CovHt.HTLatB
