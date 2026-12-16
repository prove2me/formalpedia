-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.flat_eq_const_mul_unitAn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:04.165061+00:00
-- url     : https://prove2.me/submissions/6cb7b9f0-99c1-4f6b-b428-a5c4acc13e9f

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_dd.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFramesAnalyticStatement
import Definitions.hex_15.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEigenLineGeneratorStatement
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionsFlatAgreeStatement
import Definitions.hex_43.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicChartNearPointStatement
import Definitions.hex_a4.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentOpenStalksDomainStatement
import Definitions.hex_41.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunctionStatement
import Definitions.hex_b1.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointValueHolomorphicStatement
import Definitions.hex_57.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionAnalyticNorm
import Theorems.hex_cc.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Cmp_valAt_unique
import Theorems.hex_81.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Cmp_iMulti_eq_smul
import Theorems.hex_2d.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Cmp_ext_frames
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FlatOnModel_of_gen
import Theorems.hex_65.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_gen
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e5.hex_00.Thm_GlobalTheory_T_eigen_frames_analytic
import Theorems.hex_8c.hex_ae.Thm_GlobalTheory_T_eigen_lattice_vector_bundle
import Theorems.hex_d4.hex_57.Thm_GlobalTheory_T_frame_functions_flat_agree
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_T_wedge_eigen_line_generator
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d5.hex_89.Thm_GlobalTheory_WeightGen_HasGen_of_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ef.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_of_gen
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : Geo.ResK.ResKStatement → GagaSections → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : Set (Xo.XF c)) (Z : CptOver Y U) (τ : E →+* ℂ) (σ : c.F →+* ℂ) (Φ : CFn Xo c) (φ : FrameFn Xo c), (Function.Injective β ∧ IsNoetherianRing O ∧ ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a) → 1 ≤ D.p + D.q → τ (H.rt : E) = H.rt0 → σ (tauIn c τ H.rt) = H.rt0 → Z.IsGeom → IsUnitAn τ σ Φ → IsLineFn U τ φ → FlatOnModel Z τ φ → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y v w, IsFramed U τ σ y v w → φ ℂ y v w = κ * Φ y v w := by
  intro hR hG E _ _ _ H D l Xo c O _ β Y U Z τ σ Φ φ hO hpq hτ hσ hgeo hΦ hL hF
  obtain ⟨h1, h2, -, ⟨p₀, hp₀⟩⟩ := GlobalTheory.T.eigen_lattice_vector_bundle E H D l Xo c O β Y U Z τ hO hτ
  obtain ⟨N₁, hN₁, b₁, sb₁, fb₁⟩ := h1 p₀ hp₀
  obtain ⟨N₂, hN₂, b₂, sb₂, fb₂⟩ := h2 p₀ hp₀
  have l₁ := (fb₁ p₀ hp₀ hN₁).1
  have l₂ := (fb₂ p₀ hp₀ hN₂).1
  obtain ⟨f, κ₀, W, hκ₀, hgW, hgen, hpts⟩ :=
    GlobalTheory.T.eigen_frames_analytic hR hG E H D l Xo c O β Y U Z τ σ Φ b₁ b₂ hO hpq hτ hσ hgeo hΦ l₁ sb₁ l₂ sb₂
  obtain ⟨φ₀, hL₀, hrep⟩ := GlobalTheory.T.wedge_eigen_line_generator E H D l Xo c O β Y U Z τ _ _ hO hτ hgen
  have hF₀ := FlatOnModel.of_gen hL₀ hgen hrep
  obtain ⟨x, hx, hsc⟩ := GlobalTheory.T.frame_functions_flat_agree E H D l Xo c O β Y U Z τ φ₀ φ hO hτ hgeo hL₀ hF₀ hL hF
  have hext := Cmp.ext_frames Z hO hτ hΦ hL₀ hrep
    (fun c₁ lc sc => by
      obtain ⟨d, hd⟩ := Cmp.iMulti_eq_smul lc (sb₁.trans sc.symm)
      exact ⟨f * d, by rw [hd, smul_smul]⟩)
    (fun c₂ lc sc => Cmp.iMulti_eq_smul lc (sb₂.trans sc.symm))
    W hgW (κ₀ := κ₀)
    (fun y h₁ h₂ h₃ => by
      obtain ⟨v, w, hf, hv, hval⟩ := hpts y h₁ h₂ h₃
      have := hrep ℂ σ y v w b₁ b₂ f 1 hf rfl (one_smul _ _).symm hv.1 hv.2
      rw [div_one] at this
      exact ⟨v, w, hf, Cmp.valAt_unique Z.gen this hval⟩)
  refine ⟨σ x * κ₀, mul_ne_zero ((map_ne_zero σ).2 hx) hκ₀, fun y v w hf => ?_⟩
  rw [hsc ℂ σ y v w hf, hext y v w hf, _root_.mul_assoc]
end GlobalTheory.CompanionTheory.Ar.Flat
