-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.coneTangent_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:29:53.680676+00:00
-- url     : https://prove2.me/submissions/8570679e-5137-44b6-8a95-8f6890a1b08b

import Mathlib
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
import Definitions.hex_ce.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjHoloLocal
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_72.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PChartVelLift
import Definitions.hex_85.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PInjectiveHolomorphicInverse
import Definitions.hex_02.hex_30.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChart
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Theorems.hex_d3.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_projHoloLocal
import Theorems.hex_e3.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_finrank_coneTangent_le
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_16.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasDerivAt_eval_comp_281b6ebfd13d
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.NineStatements Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open ReciprocityTheory.AnForm.M (IsCompatChart)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (M : XModel D)
    (e : OpenPartialHomeomorph M.Xc (Fin D.n → ℂ)) (he : IsCompatChart M.atlas e)
    (z : (Σ k, ι k) → ℂ) (hz : z ∈ mcPts (mCoordIdeal D.y)) (hze : M.proj z ∈ e.source)
    (w : (Σ k, ι k) → ℂ) (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal D.y) z w) :
    ∃ γ : ℂ → (Σ k, ι k) → ℂ, γ 0 = z ∧ HasDerivAt γ w 0 ∧ AnalyticAt ℂ γ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ mcPts (mCoordIdeal D.y) := by
  classical
  have hMH : IsMultiHomogIdeal (mCoordIdeal D.y) := D.arith.2.1.2.1
  obtain ⟨W, hWo, hzW, F, hFd, hF⟩ := projHoloLocal II Ψ K ι Ω E D M e he z hz hze
  obtain ⟨U, hUo, hxU, σ, hσ, hσh⟩ := M.sections (M.proj z)

  set W₀ : Set (Fin D.n → ℂ) := e.target ∩ e.symm ⁻¹' U with hW₀def
  set g : (Fin D.n → ℂ) → (Σ k, ι k) → ℂ := fun u => σ (e.symm u) with hgdef
  have hW₀o : IsOpen W₀ := e.isOpen_inter_preimage_symm hUo
  have hg : AnalyticOnNhd ℂ g W₀ := by
    intro u hu
    refine analyticAt_pi_iff.2 fun p => ?_
    obtain ⟨j, hj⟩ := M.atlas.cover (e.symm u)
    have h1 : AnalyticAt ℂ (M.atlas.chart j ∘ e.symm) u := (he j).2 u ⟨hu.1, hj⟩
    have h2 : AnalyticAt ℂ ((fun y => σ y p) ∘ (M.atlas.chart j).symm) (M.atlas.chart j (e.symm u)) :=
      hσh p j _ ⟨(M.atlas.chart j).map_source hj, by
        simp only [Set.mem_preimage, (M.atlas.chart j).left_inv hj]; exact hu.2⟩
    refine (AnalyticAt.comp (g := (fun y => σ y p) ∘ (M.atlas.chart j).symm)
      (f := M.atlas.chart j ∘ e.symm) h2 h1).congr ?_
    filter_upwards [(e.continuousAt_symm hu.1).preimage_mem_nhds
      ((M.atlas.chart j).open_source.mem_nhds hj)] with u' hu'
    simp only [Function.comp, (M.atlas.chart j).left_inv hu']
  have hgmem : ∀ u ∈ W₀, g u ∈ mcPts (mCoordIdeal D.y) ∧ M.proj (g u) = e.symm u := fun u hu => hσ _ hu.2
  set u₀ : Fin D.n → ℂ := e (M.proj z) with hu₀def
  have hsym : e.symm u₀ = M.proj z := e.left_inv hze
  have hu₀ : u₀ ∈ W₀ := ⟨e.map_source hze, by simp only [Set.mem_preimage, hsym]; exact hxU⟩
  obtain ⟨c₀, hc₀, hzc⟩ := (M.fibre _ (hgmem u₀ hu₀).1 _ hz).1 (by rw [(hgmem u₀ hu₀).2, hsym])

  set T : Set (K → ℂ) := {c | ∀ k, c k ≠ 0} with hTdef
  have hTo : IsOpen T := by
    have : T = ⋂ k, (fun c : K → ℂ => c k) ⁻¹' {0}ᶜ := by ext c; simp [hTdef]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_compl_singleton.preimage (continuous_apply k)
  set Φ : (Fin D.n → ℂ) × (K → ℂ) → (Σ k, ι k) → ℂ := fun q => torusSmul q.2 (g q.1) with hΦdef
  have hΦ : AnalyticOnNhd ℂ Φ (W₀ ×ˢ T) := by
    intro q hq
    refine analyticAt_pi_iff.2 fun p => ?_
    have ha : AnalyticAt ℂ (fun q : (Fin D.n → ℂ) × (K → ℂ) => q.2 p.1) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : K => ℂ) p.1).analyticAt _).comp analyticAt_snd
    have hb : AnalyticAt ℂ (fun q : (Fin D.n → ℂ) × (K → ℂ) => g q.1 p) q :=
      (analyticAt_pi_iff.1 (hg q.1 hq.1) p).comp analyticAt_fst
    exact ha.mul hb
  set q₀ : (Fin D.n → ℂ) × (K → ℂ) := (u₀, c₀) with hq₀def
  have hq₀ : q₀ ∈ W₀ ×ˢ T := ⟨hu₀, hc₀⟩
  have hΦ₀ : Φ q₀ = z := hzc.symm
  have hΦmem : ∀ q ∈ W₀ ×ˢ T, Φ q ∈ mcPts (mCoordIdeal D.y) := fun q hq =>
    mcPts_smul hMH q.2 hq.2 (hgmem q.1 hq.1).1
  have hΦproj : ∀ q ∈ W₀ ×ˢ T, M.proj (Φ q) = e.symm q.1 := fun q hq =>
    (((M.fibre _ (hgmem q.1 hq.1).1 _ (hΦmem q hq)).2 ⟨q.2, hq.2, rfl⟩).symm).trans (hgmem q.1 hq.1).2
  set L := fderiv ℂ Φ q₀ with hLdef
  have hL : HasFDerivAt Φ L q₀ := (hΦ q₀ hq₀).differentiableAt.hasFDerivAt

  have hline : ∀ a : (Fin D.n → ℂ) × (K → ℂ), HasDerivAt (fun s : ℂ => q₀ + s • a) a 0 := fun a => by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const a).const_add q₀
  have hδ : ∀ a, HasDerivAt (fun s : ℂ => Φ (q₀ + s • a)) (L a) 0 := fun a =>
    hL.comp_hasDerivAt_of_eq (0 : ℂ) (hline a) (by simp)
  have hev : ∀ a : (Fin D.n → ℂ) × (K → ℂ), ∀ᶠ s in 𝓝 (0 : ℂ), q₀ + s • a ∈ W₀ ×ˢ T := fun a => by
    have h := (hline a).continuousAt.preimage_mem_nhds
      ((hW₀o.prod hTo).mem_nhds (by simpa using hq₀))
    exact h
  have hval : ∀ a : (Fin D.n → ℂ) × (K → ℂ), Φ (q₀ + (0 : ℂ) • a) = z := fun a => by simp [hΦ₀]

  have htan : ∀ a, L a ∈ coneTan (mCoordIdeal D.y) z := by
    intro a f hf
    have hder := hasDerivAt_eval_comp (map (Int.castRingHom ℂ) f) (hδ a)
    rw [hval a] at hder
    have hzero : (fun s : ℂ => eval (Φ (q₀ + s • a)) (map (Int.castRingHom ℂ) f)) =ᶠ[𝓝 0]
        fun _ => (0 : ℂ) := by
      filter_upwards [hev a] with s hs
      exact (hΦmem _ hs).2 f hf
    exact hder.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzero)

  have hFz : HasFDerivAt F (fderiv ℂ F z) z := (hFd.differentiableAt (hWo.mem_nhds hzW)).hasFDerivAt
  have hFL : ∀ a, fderiv ℂ F z (L a) = a.1 := by
    intro a
    have hWδ : ∀ᶠ s in 𝓝 (0 : ℂ), Φ (q₀ + s • a) ∈ W :=
      (hδ a).continuousAt.preimage_mem_nhds (hWo.mem_nhds (by simpa [hΦ₀] using hzW))
    have h1 : HasDerivAt (fun s : ℂ => F (Φ (q₀ + s • a))) (fderiv ℂ F z (L a)) 0 :=
      hFz.comp_hasDerivAt_of_eq (0 : ℂ) (hδ a) (hval a).symm
    have h2 : HasDerivAt (fun s : ℂ => (q₀ + s • a).1) a.1 0 :=
      (ContinuousLinearMap.fst ℂ (Fin D.n → ℂ) (K → ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hline a)
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hev a, hWδ] with s hs hsW
    rw [← (hF _ ⟨hsW, hΦmem _ hs⟩).2, hΦproj _ hs]
    exact e.right_inv hs.1.1
  have hLb : ∀ b : K → ℂ, L (0, b) = torusSmul b (g u₀) := by
    intro b
    have h1 := hδ (0, b)
    have h2 : HasDerivAt (fun s : ℂ => Φ (q₀ + s • ((0 : Fin D.n → ℂ), b))) (torusSmul b (g u₀)) 0 := by
      refine hasDerivAt_pi.2 fun p => ?_
      have h := (((hasDerivAt_id (0 : ℂ)).mul_const (b p.1)).const_add (c₀ p.1)).mul_const (g u₀ p)
      simpa [hΦdef, hq₀def, torusSmul] using h
    exact h1.unique h2
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun a ha => ?_
    have h1 : a.1 = 0 := by rw [← hFL a, ha, map_zero]
    obtain ⟨a1, b⟩ := a
    obtain rfl : a1 = 0 := h1
    have h2 := hLb b
    rw [ha] at h2
    refine Prod.ext rfl (funext fun k => ?_)
    obtain ⟨i, hi⟩ := (hgmem u₀ hu₀).1.1 k
    have h3 := congrFun h2 ⟨k, i⟩
    simpa [torusSmul, hi] using h3.symm

  let Ll : ((Fin D.n → ℂ) × (K → ℂ)) →ₗ[ℂ] ((Σ k, ι k) → ℂ) := L.toLinearMap
  have hle : LinearMap.range Ll ≤ coneTan (mCoordIdeal D.y) z := by
    rintro _ ⟨a, rfl⟩
    exact htan a
  have hdim : Module.finrank ℂ (coneTan (mCoordIdeal D.y) z) ≤
      Module.finrank ℂ (LinearMap.range Ll) := by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective Ll from hinj)]
    have := finrank_coneTangent_le K ι Ω D.y D.n D.arith D.smoothGeneric z hz
      (coneTan (mCoordIdeal D.y) z) (fun v hv => hv)
    simpa [Module.finrank_prod] using this
  have heq := Submodule.eq_of_le_of_finrank_le hle hdim
  have hwT : w ∈ coneTan (mCoordIdeal D.y) z := hw
  rw [← heq] at hwT
  obtain ⟨a, rfl⟩ := hwT
  refine ⟨fun s => Φ (q₀ + s • a), hval a, hδ a, ?_, ?_⟩
  · have hl : AnalyticAt ℂ (fun s : ℂ => q₀ + s • a) 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (hΦ _ (by simpa using hq₀)).comp_of_eq hl (by simp)
  · filter_upwards [hev a] with s hs
    exact hΦmem _ hs
end GlobalTheory.CompanionTheory.Ar.Giv
