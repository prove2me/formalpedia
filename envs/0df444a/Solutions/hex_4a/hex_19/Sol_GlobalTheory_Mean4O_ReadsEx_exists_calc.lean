-- Prove2me | solution 1 for GlobalTheory.Mean4O.ReadsEx.exists_calc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:49:17.701737+00:00
-- url     : https://prove2.me/submissions/1b2feaf4-6846-4f4d-9978-6fdfd4a363c1

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEq
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjective
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_a3.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsConnectedStatement
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_5d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponentStatement
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverFunctionFieldEmbeddingStatement
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndexStatement
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLineBundleInducedStatement
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationInducedMetricStatement
import Definitions.hex_a3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationLinearCombinationStatement
import Definitions.hex_fc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntPullbackEqMongeAmpereStatement
import Definitions.hex_b8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionLogNormStatement
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_04.hex_28.Thm_GlobalTheory_LineNorm_Good_change
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6c.hex_25.Thm_GlobalTheory_Mean4O_CalcModel_calcWith_top
import Theorems.hex_b9.hex_12.Thm_GlobalTheory_Mean4O_CalcModel_numOn_of
import Theorems.hex_4e.hex_4b.Thm_GlobalTheory_Mean4O_hessRel_fnB
import Theorems.hex_55.hex_ae.Thm_GlobalTheory_Published_ArCalc_arChange
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_Published_ArCalc_arExists
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_38.hex_a4.Thm_GlobalTheory_T_chInt_pullback_eq_monge_ampere
import Theorems.hex_c7.hex_20.Thm_GlobalTheory_T_hessian_relation_linear_combination
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_94.Thm_P2M_GlobalTheory_Mean4O_Cover___pos_7973947e98c5
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.ReadsEx
open InhabCalc CalcModel
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.Mean4O.ReadsEx
theorem _root_.solution (hA : GlobalTheory.Published.ArCalc) (V : Cover Y) {e : ℕ} {M : Man e} (I : ManIs M Y) (he : Y.dim = e) {ι : Type}
    [Fintype ι] (L : ι → HermLB V.p) (P : ι → M.Pot) (hP : ∀ i a, ReciprocityTheory.AnForm.M.IsPotential (M.A a) (P i a))
    (h : ∀ ε π, V.IsDown I ε π → ∀ i, HessRel ε π (L i) (P i)) :
    ∃ Φ, ∀ ε π, V.IsDown I ε π → (calcWith P hP Φ).NumOn ε π V.ν L (cls M P hP) := by
  have hX : IsArithVar V.p e := he ▸ V.ar
  obtain ⟨Φ₀, hΦ₀⟩ := ((hA.arExists _ V.X V.p e hX).2 ι L).1
  refine ⟨V.ν⁻¹ • Φ₀, fun ε π hd => numOn_of hA.arChange hX _ _ (fun u hu hu' hc n f hf => ?_) fun n => ?_⟩
  · let K := calcWith P hP (V.ν⁻¹ • Φ₀)
    refine GlobalTheory.T.chInt_pullback_eq_monge_ampere F Y V e M I ε π he hd _ _ (K.firstChern_isPotential _) (GlobalTheory.T.hessian_relation_linear_combination F Y V e M I ε π hd _ _
      (fun o : Option ι => o.elim (fun a => LocPot.ofFun (u a)) P) n _ ?_ (K.firstChern_isPotential _) ?_ fun a j y hy w => ?_) f hf
    · rintro (_ | i) a
      · exact isPotential_ofFun _ _ (hu a)
      · exact hP i a
    · rintro (_ | i)
      · exact hessRel_fnB ε π u hu' hc
      · exact h ε π hd i
    · change leviL K a j y hy w _ = _
      rw [Fintype.sum_option, map_add, map_sum, map_smul, add_comm]
      refine congrArg₂ (· + ·) (congrArg (_ * ·) (K.c1_ar u hu a j y hy w)) (Finset.sum_congr rfl fun i _ => ?_)
      refine ((leviL K a j y hy w).map_smul _ _).trans ?_
      exact congrArg (_ * ·) (leviEq_of_φ _ (first_chern_class_potential M P hP i a) j y hy w)
  · have := calcWith_top P hP (V.ν⁻¹ • Φ₀) fun i => (n i : ℝ)
    erw [this]
    rw [LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ V.ν_pos.ne']
    exact hΦ₀.1 n
end GlobalTheory.Mean4O.ReadsEx
