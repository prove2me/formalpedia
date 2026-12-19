-- Prove2me | solution 1 for GlobalTheory.UpTie.LeadCount.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T06:41:31.052117+00:00
-- url     : https://prove2.me/submissions/435d7a14-70fb-4105-a797-2d60d8c863ef

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeadingProductsIndependentModuloDeepProducts
import Definitions.hex_da.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardExponentsAndChooseRatioBoundsPair
import Definitions.hex_3b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinrankDomainSpanLeBinomialStatement
import Definitions.hex_74.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BddMulProd
import Theorems.hex_8b.hex_83.Thm_GlobalTheory_UpTie_LeadCount_bdd_mul_pow
import Theorems.hex_74.hex_3f.Thm_GlobalTheory_UpTie_LeadCount_bdd_mul_prod
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cf.hex_81.Thm_GlobalTheory_ClosedDiscontinuity_propDisc_closed
import Theorems.hex_17.hex_59.Thm_GlobalTheory_LeadIndep_mem_multiLt
import Theorems.hex_5a.hex_0c.Thm_GlobalTheory_LeadJets_cpt_zero
import Theorems.hex_bb.hex_cf.Thm_GlobalTheory_LeadJets_mem_multiLt
import Theorems.hex_8f.hex_17.Thm_GlobalTheory_Shares_LeadDeep_indep_disjoint
import Theorems.hex_0a.hex_2b.Thm_GlobalTheory_T_finrank_domain_span_le_binomial
import Theorems.hex_9c.hex_9f.Thm_GlobalTheory_card_exponents_and_choose_ratio_bounds
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_47.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_zero
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_cpt_zero
import Theorems.hex_df.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_interpStatement_holds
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UpTie GlobalTheory.UpTie.LeadCount
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.UpTie.LeadCount
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa), Margins X Xa → deepM X Xa Fl ≤ domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L)) ∧ Fl.δ * (Xa.T - 1).choose (nd X) + Module.finrank ℂ (deepM X Xa Fl) ≤ Module.finrank ℂ (domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L))) := by
  classical
  intro E _ _ _ r X Xa Fl hM
  obtain ⟨⟨bb, m, h1, h2, h3⟩, -, hL, -, hcusp⟩ := hM
  have hn := Xa.n_ge
  have hT : nd X < Xa.T := by have := Xa.T_ge; nlinarith
  have hsb : ∀ k, X.IsBddSec Xa.L (Fl.s k) := fun k => (Fl.s_van k).1.1
  have hdeep : deepM X Xa Fl ≤ domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L)) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro P ⟨α, g, hα, hg, rfl⟩
    apply hcusp
    have h := bdd_mul_prod X hg.1 hsb α Finset.univ
    rw [hα, add_assoc, ← add_smul, Nat.add_sub_cancel' hT.le] at h
    convert h using 1
    funext x
    simp [monoM, Finset.prod_apply, mul_comm]
  refine ⟨hdeep, ?_⟩
  have hF : ∀ j : Fin Fl.δ, ∃ F ∈ X.SSgt Xa.Fp 0, ∀ j', F (Fl.xs j') = if j' = j then 1 else 0 := fun j =>
    interpStatement_holds r X Xa Fl (GlobalTheory.ClosedDiscontinuity.propDisc_closed _ _)
      ⟨bb, m, h1, h2, fun x0 hx0 z hz ξ => by simpa using h3 0 (by simp) x0 hx0 z hz ξ⟩ hL
      (fun P hP => by simpa using hcusp 0 P (by simpa using hP)) (fun j' => if j' = j then 1 else 0)
  choose F hFss hFval using hF
  have hind : ∀ {G : Wt X.Ψ r} (f : Frame X.Ψ r → ℂ), X.IsSec G f → ∀ x,
      DifferentiableOn ℂ (fun z => X.dom.indicator f (cpt X x z)) (OmF X x) := fun f hf x =>
    (OntoB.hol_comp X x hf.1).congr fun z hz => Set.indicator_of_mem (show cpt X x z ∈ X.dom from hz) f
  have hz0 : ∀ i a, Fl.s a (Fl.xs i) = 0 := by
    intro i
    refine (Fl.S_eq _ (Fl.xs_mem i)).2
      ⟨i, 1, X.Γ.one_mem, fun τ => (1 : Matrix (Fin r) (Fin r) ℂ), ?_, ?_⟩
    · intro τ
      refine ⟨?_, fun a c h => Matrix.one_apply_ne h.ne'⟩
      show (1 : Matrix (Fin r) (Fin r) ℂ).det ≠ 0
      simp
    · funext τ
      show mat (Fl.xs i) τ = ((1 : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 *
        (mat (Fl.xs i) τ * (1 : Matrix (Fin r) (Fin r) ℂ))
      simp
  have key := GlobalTheory.Shares.LeadDeep.indep_disjoint Xa.T (Xa.T - nd X) Fl.xs Fl.s Fl.w0
    (fun k => X.dom.indicator (F k)) ((fun f => X.dom.indicator f) '' X.SS (Xa.Fp + nd X • Xa.L))
    (fun q => ⟨nd X, rfl, cpt X (Fl.xs q), OmF X (Fl.xs q), OntoB.isOpen_OmF X _,
      by show cpt X (Fl.xs q) 0 ∈ X.dom
         rw [IW.cpt_zero]; exact Fl.xs_mem q,
      IW.cpt_zero X _, fun k => OntoB.hol_comp X _ (hsb k).1.1, OntoB.hol_comp X _ Fl.weightForm_vanishes.1.1.1.1,
      fun i => hind _ (hFss i).1.1.1 _,
      by rintro f ⟨g, hg, rfl⟩; exact hind _ hg.1.1 _, hz0 q, Fl.w0_ne q, Fl.coord q⟩)
    (by
      refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
      have := congrFun hc j
      simpa [vals, Finset.sum_apply, Set.indicator_of_mem (Fl.xs_mem j), hFval] using this)
  obtain ⟨hli, hdis⟩ := key
  have hD : Submodule.span ℂ {g | ∃ (α : Fin (nd X) → ℕ) (f : Frame X.Ψ r → ℂ), ∑ i, α i = Xa.T - nd X ∧
      f ∈ (fun f => X.dom.indicator f) '' X.SS (Xa.Fp + nd X • Xa.L) ∧ g = (∏ i, Fl.s i ^ α i) * f} =
      deepM X Xa Fl := by
    unfold deepM domSpan
    congr 1
    have e : ∀ (α : Fin (nd X) → ℕ) (g : Frame X.Ψ r → ℂ), (∏ i, Fl.s i ^ α i) * X.dom.indicator g =
        X.dom.indicator fun x => monoM X Fl.s α x * g x := by
      intro α g
      funext x
      by_cases hx : x ∈ X.dom <;> simp [hx, monoM, Finset.prod_apply]
    ext P
    constructor
    · rintro ⟨α, f, hα, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨α, g, hα, hg, rfl⟩, (e α g).symm⟩
    · rintro ⟨f, ⟨α, g, hα, hg, rfl⟩, rfl⟩
      exact ⟨α, _, hα, ⟨g, hg, rfl⟩, (e α g).symm⟩
  rw [hD] at hdis
  letI : Fintype {α : Fin (nd X) → ℕ // ∑ i, α i < Xa.T - nd X} :=
    Fintype.subtype (multiLt (nd X) (Xa.T - nd X)) fun _ => GlobalTheory.LeadIndep.mem_multiLt
  have hrk := finrank_span_eq_card hli
  have hcard := (GlobalTheory.card_exponents_and_choose_ratio_bounds (nd X) Xa.T).1 (by omega) hT
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard] at hrk
  set A := Submodule.span ℂ (Set.range fun p : {α : Fin (nd X) → ℕ // ∑ i, α i < Xa.T - nd X} × Fin Fl.δ =>
      (∏ i, Fl.s i ^ p.1.1 i) * Fl.w0 ^ (Xa.T - ∑ i, p.1.1 i) * X.dom.indicator (F p.2)) with hA
  have hAle : A ≤ domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L)) := by
    refine Submodule.span_mono ?_
    rintro P ⟨⟨⟨α, hα⟩, k⟩, rfl⟩
    refine ⟨F k * (∏ i, Fl.s i ^ α i) * Fl.w0 ^ (Xa.T - ∑ i, α i), hcusp _ _ ?_, ?_⟩
    · have h := bdd_mul_pow X (bdd_mul_prod X (hFss k).1.1 hsb α Finset.univ) Fl.weightForm_vanishes.1.1 (Xa.T - ∑ i, α i)
      rwa [add_assoc, ← add_smul, Nat.add_sub_cancel' (by omega)] at h
    · funext x
      by_cases hx : x ∈ X.dom
      · simp only [Set.indicator_of_mem hx, Pi.mul_apply]
        ring
      · simp [hx]
  haveI := (GlobalTheory.T.finrank_domain_span_le_binomial E r X Xa Fl).1
  haveI : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le hAle
  haveI : FiniteDimensional ℂ (deepM X Xa Fl) := Submodule.finiteDimensional_of_le hdeep
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (deepM X Xa Fl)
  rw [hdis.eq_bot, finrank_bot, add_zero, hrk] at hsum
  have hle := Submodule.finrank_mono (sup_le hAle hdeep)
  rw [mul_comm, ← hsum]
  exact hle
end GlobalTheory.UpTie.LeadCount
