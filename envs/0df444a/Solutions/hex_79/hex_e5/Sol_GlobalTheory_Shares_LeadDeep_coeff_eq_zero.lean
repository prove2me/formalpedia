-- Prove2me | solution 1 for GlobalTheory.Shares.LeadDeep.coeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:45:21.654485+00:00
-- url     : https://prove2.me/submissions/1ae06fd9-8d0d-4f54-874b-ae3f4067ef10

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_41.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeadMCoeffEqZero
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumMultiLtSucc
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemSpanCuspReadingsIffComponents
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeadingProductsIndependentModuloDeepProducts
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_16.hex_89.Thm_GlobalTheory_JetsPure_monomial_isBigO
import Theorems.hex_10.hex_d9.Thm_GlobalTheory_LeadIndep_lowest_degree
import Theorems.hex_17.hex_59.Thm_GlobalTheory_LeadIndep_mem_multiLt
import Theorems.hex_64.hex_44.Thm_PI_PoleLengthCount_bound
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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


section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
namespace GlobalTheory.Shares.LeadDeep
private theorem isBigO_norm_pow_of_mem_span_monomial_mul {Y : Type} {D : ℕ} (a : ℕ) (x : Y) (s : Fin D → Y → ℂ) (H : Set (Y → ℂ))
    (φ : V D → Y) (U : Set (V D)) (hU : IsOpen U) (h0U : (0 : V D) ∈ U) (hφ0 : φ 0 = x)
    (hs : ∀ k, DifferentiableOn ℂ (fun z => s k (φ z)) U)
    (hH : ∀ f ∈ H, DifferentiableOn ℂ (fun z => f (φ z)) U) (hs0 : ∀ k, s k x = 0) (g : Y → ℂ)
    (hg : g ∈ Submodule.span ℂ
      {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧ g = (∏ i, s i ^ α i) * f}) :
    (fun z => g (φ z)) =O[𝓝 0] fun z : V D => ‖z‖ ^ a := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, f, hα, hf, rfl⟩ := hg
    have h1 := GlobalTheory.JetsPure.monomial_isBigO (fun k z => s k (φ z))
      (fun k => (hs k).differentiableAt (hU.mem_nhds h0U)) (fun k => by simp only [hφ0, hs0]) α
    have h2 : (fun z => f (φ z)) =O[𝓝 (0 : V D)] (fun _ => (1 : ℝ)) :=
      Filter.Tendsto.isBigO_one ℝ (((hH f hf).differentiableAt (hU.mem_nhds h0U)).continuousAt)
    have h3 := h1.mul h2
    rw [hα] at h3
    simpa [Finset.prod_apply] using h3
  | zero => simpa using Asymptotics.isBigO_zero (fun z : V D => ‖z‖ ^ a) (𝓝 (0 : V D))
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul r x _ hx => simpa using hx.const_mul_left r
private theorem coeff_lemma_3 {D : ℕ} (M : Finset (Fin D → ℕ)) (A : (Fin D → ℕ) → ℂ)
    (h : ∀ y : Fin D → ℂ, ∑ α ∈ M, A α * ∏ q, y q ^ α q = 0) : ∀ α ∈ M, A α = 0 := by
  classical
  let p : MvPolynomial (Fin D) ℂ :=
    ∑ α ∈ M, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (A α)
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro y
    simp only [p, map_sum, MvPolynomial.eval_monomial, map_zero]
    rw [← h y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp
  intro α hα
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α)) hp
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at h1
  rw [Finset.sum_eq_single α] at h1
  · simpa using h1
  · intro β _ hβα
    rw [if_neg]
    intro h'
    exact hβα (Finsupp.equivFunOnFinite.symm.injective h')
  · intro h'
    exact absurd hα h'
private theorem gs_id_linComb_eq_trF_mul_sval {Y : Type} {D m : ℕ} (T a d : ℕ) (x : Y) (s : Fin D → Y → ℂ) (w0 : Y → ℂ)
    (θ : Fin m → Y → ℂ) (H : Set (Y → ℂ)) (φ : V D → Y) (U : Set (V D)) (hU : IsOpen U)
    (h0U : (0 : V D) ∈ U) (hφ0 : φ 0 = x)
    (hs : ∀ k, DifferentiableOn ℂ (fun z => s k (φ z)) U)
    (hw : DifferentiableOn ℂ (fun z => w0 (φ z)) U)
    (hθ : ∀ i, DifferentiableOn ℂ (fun z => θ i (φ z)) U)
    (hH : ∀ f ∈ H, DifferentiableOn ℂ (fun z => f (φ z)) U) (hs0 : ∀ k, s k x = 0) (hw0 : w0 x ≠ 0)
    (hdet : (fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s k (φ z) / w0 (φ z) : V D)) 0).det ≠ 0)
    (c : (Fin D → ℕ) → Fin m → ℂ) (hlow : ∀ α ∈ multiLt D a, ∀ k, c α k ≠ 0 → d ≤ ∑ q, α q)
    (hda : d < a)
    (hmem : (fun y => ∑ α ∈ multiLt D a, ∑ k, c α k * (∏ q, s q y ^ α q) * w0 y ^ (T - ∑ q, α q) * θ k y) ∈
      Submodule.span ℂ {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧ g = (∏ i, s i ^ α i) * f}) :
    ∀ α ∈ multiLt D a, ∑ q, α q = d → ∑ k, c α k * θ k x = 0 := by
  obtain ⟨C, hC⟩ := (isBigO_norm_pow_of_mem_span_monomial_mul a x s H φ U hU h0U hφ0 hs hH hs0 _ hmem).bound
  have hb : ∃ C : ℝ, ∀ᶠ v in 𝓝 (0 : V D), ‖∑ α ∈ multiLt D a, ∑ k,
      c α k * (∏ q, s q (φ v) ^ α q) * w0 (φ v) ^ (T - ∑ q, α q) * θ k (φ v)‖ ≤ C * ‖v - 0‖ ^ a :=
    ⟨C, by filter_upwards [hC] with v hv; simpa only [sub_zero, norm_pow, norm_norm] using hv⟩
  have hL := GlobalTheory.LeadIndep.lowest_degree U hU 0 h0U (fun k z => s k (φ z)) (fun z => w0 (φ z))
    (fun k z => θ k (φ z)) (multiLt D a) T a d c hs hw hθ (fun k => by simp only [hφ0, hs0])
    (by simpa only [hφ0] using hw0) hlow hda hb
  simp only [hφ0] at hL
  have hsurj : Function.Surjective
      (fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s k (φ z) / w0 (φ z) : V D)) 0) := by
    have hu : IsUnit ((fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s k (φ z) / w0 (φ z) : V D)) 0 :
        V D →L[ℂ] V D) : V D →ₗ[ℂ] V D) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact ((Module.End.isUnit_iff _).mp hu).2
  have hpoly : ∀ y : Fin D → ℂ, ∑ α ∈ multiLt D a,
      ((∑ k, c α k * θ k x) * 0 ^ (∑ q, α q - d) * w0 x ^ (∑ q, α q + (T - ∑ q, α q))) *
        ∏ q, y q ^ α q = 0 := by
    intro y
    obtain ⟨h0, hh0⟩ := hsurj (WithLp.toLp 2 y)
    have h1 := hL h0
    rw [hh0] at h1
    simpa only [PiLp.toLp_apply] using h1
  have hA := coeff_lemma_3 _ _ hpoly
  intro α hα hαd
  have h2 := hA α hα
  rw [hαd, Nat.sub_self, pow_zero, mul_one] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hw0)
end GlobalTheory.Shares.LeadDeep
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.L2DbarEstimates Topology Filter Asymptotics
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.LeadDeep
namespace GlobalTheory.Shares.LeadDeep
theorem _root_.solution {Y : Type} {δ D m : ℕ} (T a : ℕ) (xs : Fin δ → Y) (s : Fin D → Y → ℂ) (w0 : Y → ℂ)
    (θ : Fin m → Y → ℂ) (H : Set (Y → ℂ))
    (hch : ∀ q, ∃ (n : ℕ) (hn : n = D) (φ : V n → Y) (U : Set (V n)), IsOpen U ∧ 0 ∈ U ∧ φ 0 = xs q ∧
      (∀ k, DifferentiableOn ℂ (fun z => s k (φ z)) U) ∧ DifferentiableOn ℂ (fun z => w0 (φ z)) U ∧
      (∀ i, DifferentiableOn ℂ (fun z => θ i (φ z)) U) ∧ (∀ f ∈ H, DifferentiableOn ℂ (fun z => f (φ z)) U) ∧
      (∀ k, s k (xs q) = 0) ∧ w0 (xs q) ≠ 0 ∧
      (fderiv ℂ (fun z => (WithLp.toLp 2 fun k => s (Fin.cast hn k) (φ z) / w0 (φ z) : V n)) 0).det ≠ 0)
    (hθ : LinearIndependent ℂ (vals xs θ)) (c : (Fin D → ℕ) → Fin m → ℂ)
    (hmem : (fun y => ∑ α ∈ multiLt D a, ∑ k, c α k * (∏ q, s q y ^ α q) * w0 y ^ (T - ∑ q, α q) * θ k y) ∈
      Submodule.span ℂ {g | ∃ (α : Fin D → ℕ) (f : Y → ℂ), ∑ i, α i = a ∧ f ∈ H ∧ g = (∏ i, s i ^ α i) * f}) :
    ∀ α ∈ multiLt D a, ∀ k, c α k = 0 := by
  classical
  have key : ∀ d, ∀ α ∈ multiLt D a, ∑ q, α q = d → ∀ k, c α k = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro α hα hαd
      have hda : d < a := by rw [← hαd]; exact GlobalTheory.LeadIndep.mem_multiLt.mp hα
      have hlow : ∀ β ∈ multiLt D a, ∀ k, c β k ≠ 0 → d ≤ ∑ q, β q := by
        intro β hβ k hc
        by_contra hlt
        exact hc (ih _ (not_le.mp hlt) β hβ rfl k)
      have hz : ∀ q, ∑ k, c α k * θ k (xs q) = 0 := by
        intro q
        obtain ⟨n, hn, φ, U, hU, h0U, hφ0, hs, hw, hθ', hH', hs0, hw0, hdet⟩ := hch q
        subst hn
        exact gs_id_linComb_eq_trF_mul_sval T a d (xs q) s w0 θ H φ U hU h0U hφ0 hs hw hθ' hH' hs0 hw0
          (by simpa only [Fin.cast_eq_self] using hdet) c hlow hda hmem α hα hαd
      have hsum : ∑ k, c α k • vals xs θ k = 0 := by
        funext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vals, Pi.zero_apply]
        exact hz q
      exact Fintype.linearIndependent_iff.mp hθ (c α) hsum
  intro α hα k
  exact key _ α hα rfl k
end GlobalTheory.Shares.LeadDeep
