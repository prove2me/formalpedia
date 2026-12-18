-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.Arch.bound_at_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:12.130928+00:00
-- url     : https://prove2.me/submissions/1bcbff1b-912c-48ca-bc13-21c350b1d658

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AevalMemWeightZeroSections
import Definitions.hex_a8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentNormConstantModelsStatement
import Definitions.hex_ff.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompatStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_53.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginComponentSectionsStatement
import Definitions.hex_06.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodEmbeddingComponentSectionsStatement
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnReadingIntegerExponentSection
import Definitions.hex_0e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OfRealRpowNegLe
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_28.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormTowerBound
import Theorems.hex_95.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_aeval_ne_zero
import Theorems.hex_2c.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_mem_mcPts
import Theorems.hex_86.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_hasVal_hom
import Theorems.hex_d6.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_homN_eq_of_frBor
import Theorems.hex_29.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Arch_exists_frame_of_hom
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_de.hex_d2.Thm_GlobalTheory_Adelic_projSys_birational
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_AllWt_homN_nonneg
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_06.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_dom
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_e1.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Test_deg_pos
import Theorems.hex_39.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Plug_Test_gauge_ne_zero
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_68.hex_49.Thm_GlobalTheory_Mean4O_Cover_deg_pos
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_62.hex_5a.Thm_GlobalTheory_ProjVar_Var_ample_deg_pos
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.Arch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
  {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {h : GenFrEx Xo c} {e : Comp Xo c → Rul Xo c}
  {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {SS : Finset ℕ}
  {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y SS RM Fx}
namespace GlobalTheory.CompanionTheory.Ar.Plug.Arch
theorem _root_.solution [DecidableEq (CMType H)] (hG : Top.Given) (hL : CompLaws U h e) (x : ℝ)
    (hx : ∀ σ, GoodEmb c σ → ∀ k (τ : E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = x) (hpq : 1 ≤ Dw.p + Dw.q)
    (Fr : Small.GenFrame Or) (Z : Comp Xo c) (Rd : Reading Fr h Z) (u : GlobalTheory.AllWt.Weight Dw) (s : RM.Ω) (R : ℝ)
    (hR : 0 ≤ R) (hH : HodgeLe Or u s R) {f : Rul Xo c} (hf : f ∈ GlobalTheory.AllWt.secZ Xo c (GlobalTheory.AllWt.exOf Dw u 0))
    (hev : evC h Z f = trOf Rd u s) {σ : c.F →+* ℂ} (hσ : GoodEmb c σ) {k : (U σ).Comp} (hk : Over (U σ) (e Z) k)
    (x₀ : ((U σ).X k).dom) (φ : Om Z →ₐ[c.F] CAt σ)
    (hsep : ∀ y : ((U σ).X k).dom, (∀ a : WZ E, ∃ w : ℂ, w ≠ 0 ∧ ∀ g ∈ Rec.secZ Xo c a,
      rdU (U σ) g k y.1 = w * toC (φ (evC h Z g))) → ∃ t : Ix Dw → (CAt σ)ˣ, FrBor t ((U σ).un k x₀) ((U σ).un k y)) :
    GlobalTheory.AllWt.homN (U σ) x (GlobalTheory.AllWt.wtOf Dw u 0) f ⟨k, x₀.1⟩ ≤ Or.Fl.deg * R := by
  obtain ⟨uu, huu, hfr⟩ := exists_frame_of_hom hG hL x hx Fr Z Rd u hf
  obtain ⟨w, hw, hle⟩ := hH
  letI := Rd.φ.toAlgebra
  let φc : Om Z →+* ℂ := φ.toRingHom
  letI : Algebra (Om Z) ℂ := φc.toAlgebra
  haveI : CharZero (Om Z) := (RingHom.charZero_iff φc.injective).2 inferInstance
  have hdpos := GlobalTheory.CompanionTheory.Ar.Plug.Test.deg_pos Or
  haveI : Module.Finite (Om Z) RM.Ω := Module.finite_of_finrank_pos (by
    have := Rd.deg
    omega)
  set N := GlobalTheory.AllWt.homN (U σ) x (GlobalTheory.AllWt.wtOf Dw u 0) f ⟨k, x₀.1⟩ with hN
  set A := ‖φc (evC h Z f)‖ with hA
  have hN0 : 0 ≤ N := GlobalTheory.AllWt.homN_nonneg _ _ _ _ _
  have hmain : ∀ ψ : RM.Ω →ₐ[Om Z] ℂ, N * ‖ψ (s / gauge Rd u)‖ ≤ R * A ∧ (A = 0 → N = 0) := by
    intro ψ
    let ψr : RM.Ω →+* ℂ := ψ.toRingHom
    have hcomp : ∀ a, ψr (Rd.φ a) = φc a := fun a => ψ.commutes a
    have hcst : ∀ t, ψr (Or.𝔐.cst t) = σ t := fun t => by
      rw [← Rd.φ_cst t, hcomp]
      exact φ.commutes t
    obtain ⟨y', hy', hpr, heq⟩ := hfr hσ k hk ψr hcst
    obtain ⟨t, ht⟩ := hsep ⟨y', hy'⟩ fun a => by
      obtain ⟨w', hw', hg⟩ := hpr a
      exact ⟨w', hw', fun g hg' => (hg g hg').trans (by rw [hcomp]; rfl)⟩
    have hNy := homN_eq_of_frBor (U σ) hσ (hL.unf σ hσ) hpq x u hf k x₀ ⟨y', hy'⟩ t ht
    rw [hNy, hcomp, ← hN, ← hA] at heq
    have hz := mem_mcPts RM.y RM.arith.2.1.2.2 ψr
    have hHp : 0 < ∏ ρ, (Or.sing ρ).h (fun p => ψr (RM.y p)) ^ nOf u (some ρ) :=
      Finset.prod_pos fun ρ _ => zpow_pos ((Or.sing ρ).pos _ hz.1) _
    have hs := hle _ hz (aeval_ne_zero RM.y hw ψr) (ψr s)
      (hasVal_hom RM.y RM.birational RM.arith.2.1.2.2 _ s ψr)
    have hg0 : ψr (gauge Rd u) ≠ 0 := (map_ne_zero ψr).2 (GlobalTheory.CompanionTheory.Ar.Plug.Test.gauge_ne_zero Rd u)
    have hgp : 0 < ‖ψr (gauge Rd u)‖ := norm_pos_iff.2 hg0
    generalize (∏ ρ, (Or.sing ρ).h (fun p => ψr (RM.y p)) ^ nOf u (some ρ)) = Hp at *
    refine ⟨?_, fun hA0 => ?_⟩
    · have e1 : ‖ψ (s / gauge Rd u)‖ = ‖ψr s‖ / ‖ψr (gauge Rd u)‖ := by
        rw [← norm_div, ← map_div₀]
        rfl
      rw [e1, mul_div_assoc', div_le_iff₀ hgp]
      calc N * ‖ψr s‖ ≤ N * (R * Hp) := mul_le_mul_of_nonneg_left hs hN0
        _ = R * (Hp * N) := by ring
        _ = R * A * ‖ψr (gauge Rd u)‖ := by rw [heq]; ring
    · rw [hA0, mul_zero] at heq
      exact (mul_eq_zero.1 heq).resolve_left hHp.ne'
  have htr : φc (evC h Z f) = ∑ ψ : RM.Ω →ₐ[Om Z] ℂ, ψ (s / gauge Rd u) := by
    rw [hev]
    exact trace_eq_sum_embeddings ℂ
  have hcard : Fintype.card (RM.Ω →ₐ[Om Z] ℂ) = Or.Fl.deg := (AlgHom.card (Om Z) RM.Ω ℂ).trans Rd.deg
  have hsum : N * A ≤ Or.Fl.deg * R * A := by
    calc N * A ≤ N * ∑ ψ : RM.Ω →ₐ[Om Z] ℂ, ‖ψ (s / gauge Rd u)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hN0
          rw [hA, htr]
          exact norm_sum_le _ _
      _ = ∑ ψ : RM.Ω →ₐ[Om Z] ℂ, N * ‖ψ (s / gauge Rd u)‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _ψ : RM.Ω →ₐ[Om Z] ℂ, R * A := Finset.sum_le_sum fun ψ _ => (hmain ψ).1
      _ = Or.Fl.deg * R * A := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          ring
  rcases (norm_nonneg (φc (evC h Z f))).eq_or_lt with h0 | h0
  · have hne : Nonempty (RM.Ω →ₐ[Om Z] ℂ) := Fintype.card_pos_iff.1 (hcard ▸ hdpos)
    obtain ⟨ψ⟩ := hne
    rw [(hmain ψ).2 h0.symm]
    positivity
  · exact le_of_mul_le_mul_right hsum h0
end GlobalTheory.CompanionTheory.Ar.Plug.Arch
