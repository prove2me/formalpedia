-- Prove2me | solution 2 for GlobalTheory.HolDict.BaseFrame.baseFr_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:39:03.506986+00:00
-- url     : https://prove2.me/submissions/5da966cf-5c5f-4a00-a804-5be9994d1c79

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_53.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddSmulMemUnitary
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Theorems.hex_88.hex_4d.Thm_GlobalTheory_HolDict_BaseFrame_conj_eq
import Theorems.hex_9c.hex_a7.Thm_GlobalTheory_HolDict_BaseFrame_nNeg_eq
import Theorems.hex_18.hex_df.Thm_GlobalTheory_HolDict_BaseFrame_archM_mul
import Theorems.hex_ca.hex_5c.Thm_GlobalTheory_HolDict_BaseFrame_archM_det
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_b7.hex_b2.Thm_GlobalTheory_Member_RatElt_rational_elements
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_PointAtPlace_archM_mul
import Theorems.hex_c5.hex_fe.Thm_GlobalTheory_PointAtPlace_tauE_cm
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_fd.hex_82.Thm_GlobalTheory_SmoothForms_RealPts_infEmb_unique
import Theorems.hex_4e.hex_49.Thm_GlobalTheory_SmoothForms_RealPts_tauE_cm
import Theorems.hex_36.hex_8f.Thm_GlobalTheory_VolHeckeCompare_infEmb_unique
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BaseFrame
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7}
namespace GlobalTheory.HolDict.BaseFrame
theorem _root_.solution {V W : HSp D} (hV : V = W) {S : D.what₂.Tau → SPar} (M : DSModel W S) {θ : InfFam D} (hθ : IsInfFam θ)
    {r : ℕ} (hr : V.rank = r) (hr' : W.rank = r) {Comp : Type} {X : Comp → Data D.host.E r}
    {dict : GA D V → Σ k, Frame (X k).Ψ r} {Kf : Subgroup (GA D V)}
    {th : ∀ c, (X c).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (hth : ∀ k τ, IsInfEmb τ.1 (th k τ))
    (hd : DictIsUnif V dict Kf th hr) {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ} (hx : IsModelBaseFrameFamily M hr' x₀)
    (hΨ : ∀ k ρ, tauE D ρ ∈ (X k).Ψ) (hW : ∀ k, ModelW V hr (X k)) (ho : ∀ k, IsOrthogonalFrame (X k) x₀)
    (hf : ∀ h, ∃ γ ∈ GQ V, ∀ τ : (X (dict h).1).Ψ, mat (dict h).2 τ =
      Matrix.reindex (finCongr hr) (finCongr hr) (archM V (th (dict h).1 τ) (γ * h)) * x₀ τ.1) :
    BaseFr M θ hr' (castDict hV dict) := by
  subst hV
  subst hr
  show BaseFr M θ rfl dict
  have hx' : ∀ ρ, x₀ (tauE D ρ) = x0Mat M ρ := hx
  have hΨ' : ∀ k (τ : D.host.E →+* ℂ), τ ∈ (X k).Ψ ↔ ∃ ρ, τ = tauE D ρ := fun k τ => by
    refine ⟨fun h => ?_, fun ⟨ρ, h⟩ => h ▸ hΨ k ρ⟩
    have h1 := ((X k).cmType τ).1 h
    obtain ⟨ρ, hρ⟩ := (GlobalTheory.SmoothForms.RealPts.tauE_cm D τ).2 (fun ⟨ρ, hρ⟩ => h1 (hρ ▸ hΨ k ρ))
    exact ⟨ρ, hρ.symm⟩
  have hθ' : ∀ k ρ (τ : (X k).Ψ), τ.1 = tauE D ρ → th k τ = θ ρ := fun k ρ τ e =>
    GlobalTheory.SmoothForms.RealPts.infEmb_unique _ _ _ (hth k τ) (e ▸ hθ ρ)
  have hf' : ∀ g c x, dict g = ⟨c, x⟩ → ∃ γ ∈ GQ V, ∀ ρ (τ : (X c).Ψ), τ.1 = tauE D ρ →
      mat x τ = archM V (θ ρ) (γ * g) * x0Mat M ρ := by
    intro g c x hg
    have := hf g
    rw [hg] at this
    obtain ⟨γ, hγ, h⟩ := this
    refine ⟨γ, hγ, fun ρ τ e => ?_⟩
    rw [h τ, hθ' c ρ τ e, e, hx']
    rfl
  refine ⟨hΨ', fun k ρ => nNeg_eq M ρ (X k).p0_le ?_, fun h => ?_⟩
  · have h1 := ho k _ (hΨ k ρ)
    have hGm : (X k).Gm = -V.gramᵀ := (hW k).1
    rwa [hGm, hx'] at h1
  obtain ⟨γ, hγ, hfr⟩ := hf' h _ _ rfl
  refine ⟨γ, hγ, hfr, ?_⟩
  obtain ⟨-, -, ⟨x0, h0, h3⟩, -⟩ := hd
  obtain ⟨hdom, g, hg⟩ := h0 (dict h).1
  obtain ⟨β, -, hβ⟩ := hf' g _ _ hg
  obtain ⟨L, hL, -, -, -, -, -, -, -, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  have calc1 : ∀ u ρ (τ : (X (dict h).1).Ψ), τ.1 = tauE D ρ →
      mat (rmul (dict h).2 (archMat V th rfl x0 u (dict h).1)) τ = archM V (θ ρ) (γ * h) *
        ((archM V (θ ρ) (β * g))⁻¹ * archM V (θ ρ) u * archM V (θ ρ) (β * g)) * x0Mat M ρ ∧ (x0Mat M ρ).det ≠ 0 := by
    intro u ρ τ e
    have hy := (hdom τ).1
    rw [hβ ρ τ e, det_mul] at hy
    have hy' := right_ne_zero_of_mul hy
    refine ⟨?_, hy'⟩
    show (mat (dict h).2 τ * ((mat (x0 (dict h).1) τ)⁻¹ * archM V (th (dict h).1 τ) u * mat (x0 (dict h).1) τ) :
      Mt V.rank) = _
    rw [hfr ρ τ e, hβ ρ τ e, hθ' _ ρ τ e, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hy'.isUnit]
  have central : ∀ ρ m, (archM V (θ ρ) (β * g))⁻¹ * m * archM V (θ ρ) (β * g) = m := by
    classical
    intro ρ
    have : Countable D.host.E := Finsupp.Countable.of_moduleFinite (R := ℚ)
    refine conj_eq (S := Set.range (tauE D ρ)) (hH ρ).1 (hH ρ).2 (archM_det V (θ ρ) (γ * h)) (archM_det V _ _)
      (Set.countable_range _) fun u hu => ?_
    have hu' : (Pi.mulSingle ρ u : D.what₂.Tau → Mt V.rank) ∈ UG (gramAt D V) := fun ρ' => by
      by_cases c : ρ' = ρ
      · subst c
        rwa [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne c]
        show (1 : Mt V.rank)ᴴ * _ * 1 = _
        simp
    obtain ⟨h1, h2⟩ := hL _ hu'
    have h2' := h2 ρ
    rw [Pi.mulSingle_eq_same] at h2'
    obtain ⟨γ', -, e1⟩ := h3 h _ h1
    obtain ⟨δ, hδ, e2⟩ := hf' _ _ _ e1
    let τ : (X (dict h).1).Ψ := ⟨tauE D ρ, hΨ _ ρ⟩
    obtain ⟨c1, c2⟩ := calc1 (L (Pi.mulSingle ρ u)) ρ τ rfl
    have e3 : γ'.1.map (tauE D ρ) *
        mat (rmul (dict h).2 (archMat V th rfl x0 (L (Pi.mulSingle ρ u)) (dict h).1)) τ = _ := e2 ρ τ rfl
    obtain ⟨r1, -, -, -, r5⟩ := GlobalTheory.Member.RatElt.rational_elements D V
    obtain ⟨ε, hε⟩ := (r1 _).1 (mul_mem hγ (inv_mem hδ))
    have e4 := (r5 _ _ hε).2 _ _ (hθ ρ)
    refine ⟨(ε.1 * γ'.1).map (tauE D ρ), fun i j => ⟨_, rfl⟩, ?_⟩
    rw [c1, h2', ← Matrix.mul_assoc] at e3
    have e5 := congrArg (· * (x0Mat M ρ)⁻¹) e3
    simp only [Matrix.mul_nonsing_inv_cancel_right _ _ c2.isUnit] at e5
    rw [Matrix.map_mul, Matrix.mul_assoc, e5, ← e4, ← archM_mul, ← h2', ← archM_mul, h2']
    congr 1
    group
  intro u hu
  obtain ⟨γ', hγ', e1⟩ := h3 h u hu
  refine ⟨γ', hγ', _, e1, fun ρ τ e => ?_⟩
  rw [(calc1 u ρ τ e).1, central, ← archM_mul]
  rfl
end GlobalTheory.HolDict.BaseFrame
