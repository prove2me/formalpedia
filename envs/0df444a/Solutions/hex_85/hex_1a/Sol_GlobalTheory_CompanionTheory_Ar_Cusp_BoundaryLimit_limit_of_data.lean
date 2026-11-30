-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.limit_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:13:28.584709+00:00
-- url     : https://prove2.me/submissions/6a7f0455-4196-4493-a7a8-4391ebb0460d

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_b1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsKerProjStatement
import Definitions.hex_1a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartWSaturatedAndContinuousSectionStatement
import Definitions.hex_b9.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemChartWOfContinuousPeriodStatement
import Definitions.hex_38.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomialStatement
import Definitions.hex_0f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentSpanRelIndexCriterionStatement
import Definitions.hex_2a.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousChangeOfFrameStatement
import Definitions.hex_f7.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetMulNormSqDetStatement
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetImEqZeroStatement
import Definitions.hex_33.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFamilyInIdealOfIsOFamilyStatement
import Definitions.hex_e0.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NzEqNzOfAndPosStatement
import Definitions.hex_98.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosOfSemidefiniteTransversalStatement
import Definitions.hex_2b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentAppendIndependentSpanStatement
import Definitions.hex_07.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQHermitianAndRealPairingStatement
import Definitions.hex_c1.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolutionStatement
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodDecompositionNearBoundary
import Theorems.hex_85.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_contAt_act
import Theorems.hex_e1.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_li_of_det
import Theorems.hex_d9.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_contAt_form
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_99.hex_f6.Thm_GlobalTheory_T_eigenComponent_append_independent_span
import Theorems.hex_4b.hex_ce.Thm_GlobalTheory_T_eigenComponent_span_relIndex_criterion
import Theorems.hex_d9.hex_89.Thm_GlobalTheory_T_exists_continuous_change_of_frame
import Theorems.hex_47.hex_98.Thm_GlobalTheory_T_exists_eigenComponent_polynomial
import Theorems.hex_ef.hex_74.Thm_GlobalTheory_T_exists_family_in_ideal_of_isOFamily
import Theorems.hex_b8.hex_3d.Thm_GlobalTheory_T_gram_det_im_eq_zero
import Theorems.hex_47.hex_50.Thm_GlobalTheory_T_gram_det_mul_normSq_det
import Theorems.hex_97.hex_c1.Thm_GlobalTheory_T_gram_det_pos_of_semidefinite_transversal
import Theorems.hex_51.hex_7e.Thm_GlobalTheory_T_nz_eq_nzOf_and_pos
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_8f.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Regular_expCover_mem_ball_a7e28df76d18
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (L : ActPeriods E n a g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (m : ℕ) (b : Ψ → Fin m → (Fin n → ℂ) → Fin g → ℂ) (W I : Submodule (𝓞 E) Λ) (per : W →+ (Fin g → ℂ)) (s : W → (Fin n → ℂ) → Fin g → ℂ) (Hb : Matrix (Fin g) (Fin g) ℂ) (Qm : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (ρ : ℝ), IsCMFam σ → IsEigFrames (Metric.ball 0 1) L.B σ b → I ≤ W → (∀ x ∈ I, ∀ y ∈ I, L.toLogPeriods.E x y = 0) → Function.Injective per → (∀ (c : 𝓞 E) (x : W), per (c • x) = L.B 0 c (per x)) → (∀ x : W, ContinuousAt (s x) 0 ∧ s x 0 = per x ∧ ∀ w ∈ logCover L.a_le, s x (expCover a w) = L.P w x) → Hb.IsHermitian → (∀ v : Fin g → ℂ, 0 ≤ (v ⬝ᵥ Hb *ᵥ star v).re ∧ ((v ⬝ᵥ Hb *ᵥ star v).re = 0 → v ∈ Submodule.span ℂ {p | ∃ x : W, (x : Λ) ∈ I ∧ p = per x})) → ContinuousAt Qm 0 → Qm 0 = Hb → 0 < ρ → (∀ w ∈ logCover L.a_le, ‖expCover a w‖ < ρ → ∀ y : Fin g → ℂ, ∃ p : Fin g → ℂ, p - y ∈ Submodule.span ℂ (L.P w '' (I : Set Λ)) ∧ (∀ x ∈ I, p ⬝ᵥ L.H (expCover a w) *ᵥ star (L.P w x) = 0) ∧ ∀ y' : Fin g → ℂ, y' ⬝ᵥ L.H (expCover a w) *ᵥ star p = y' ⬝ᵥ Qm (expCover a w) *ᵥ star y) → ∀ ν : ℝ, PhiNormSq (L.B 0) (fun x y => y ⬝ᵥ Hb *ᵥ star x) (AddSubgroup.closure {p | ∃ x : W, (x : Λ) ∈ I ∧ p = per x}) 1 σ (fun τ i => b τ i 0) ν → 0 < ν ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ w (hw : w ∈ logCover L.a_le), ‖expCover a w‖ < δ → |(L.riem w hw).logDet (fun τ i => b τ i (expCover a w)) - Real.log ((L.riem w hw).nz σ I) - Real.log ν| < ε := by
  intro E _ _ _ n a g Λ _ _ Ψ _ L σ m b W I per s Hb Qm ρ hσ hb hIW hiso hinj hact hs hHerm hpos hQc hQ0 hρ hrep ν hν
  classical
  obtain ⟨r, k, rfl, v, q, T, hfam, hq, hT, hdet, hνeq⟩ := hν
  simp only [Fin.cast_eq_self] at hT
  obtain ⟨y, hyI, hyv, hyli, hidx⟩ := GlobalTheory.T.exists_family_in_ideal_of_isOFamily E g Λ W I per (L.B 0) r v hIW hinj hact hfam
  have h0ball : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self one_pos
  choose cf hcf using fun τ => GlobalTheory.T.exists_eigenComponent_polynomial E (σ τ)
  let f : Ψ → (Fin n → ℂ) → Fin r → Fin g → ℂ := fun τ z a => eigComp (L.B z) (σ τ) (s (y a) z)
  let qt : Ψ → (Fin n → ℂ) → Fin k → Fin g → ℂ := fun τ z c => ∑ j, T τ j (Fin.natAdd r c) • b τ j z
  let F : Ψ → (Fin n → ℂ) → Fin (r + k) → Fin g → ℂ := fun τ z => Fin.append (f τ z) (qt τ z)
  have hbc : ∀ τ j, ContinuousAt (b τ j) 0 := fun τ j =>
    (hb.1 τ j).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0ball)
  have hfc : ∀ τ a, ContinuousAt (fun z => f τ z a) 0 := by
    intro τ a'
    have e : (fun z => f τ z a') = fun z => ∑ e ∈ (cf τ).support, cf τ e • L.B z e (s (y a') z) := by
      funext z
      exact ((hcf τ) (Fin g → ℂ) (L.B z)).1 _
    rw [e]
    refine tendsto_finset_sum _ fun e _ => ?_
    exact (contAt_act L e _ (hs (y a')).1).tendsto.const_smul _
  have hqc : ∀ τ c, ContinuousAt (fun z => qt τ z c) 0 := fun τ c =>
    tendsto_finset_sum _ fun j _ => (hbc τ j).tendsto.const_smul _
  have hFc : ∀ τ i, ContinuousAt (fun z => F τ z i) 0 := by
    intro τ i
    refine Fin.addCases (fun a' => ?_) (fun c => ?_) i
    · simpa only [F, Fin.append_left] using hfc τ a'
    · simpa only [F, Fin.append_right] using hqc τ c
  have hf0 : ∀ τ a', f τ 0 a' = eigComp (L.B 0) (σ τ) (v a') := by
    intro τ a'
    simp only [f, (hs (y a')).2.1, hyv]
  have hqt0 : ∀ τ c, qt τ 0 c = q τ c := by
    intro τ c
    have := hT τ (Fin.natAdd r c)
    rw [Fin.append_right] at this
    exact this.symm
  have hF0 : ∀ τ, F τ 0 = Fin.append (fun a' => eigComp (L.B 0) (σ τ) (v a')) (q τ) := by
    intro τ
    simp only [F]
    congr 1
    · exact funext (hf0 τ)
    · exact funext (hqt0 τ)
  have hsol := fun τ => GlobalTheory.T.exists_continuous_change_of_frame n g (r + k) (fun z i => b τ i z) (F τ) (T τ) (fun i => hbc τ i) (hFc τ)
    ((hb.2 0 h0ball τ).1) (fun i => by rw [hF0 τ]; exact hT τ i) (by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0ball] with z hz i
      rw [(hb.2 z hz τ).2]
      refine Fin.addCases (fun a' => ?_) (fun c => ?_) i
      · simp only [F, Fin.append_left]
        exact ((hcf τ) (Fin g → ℂ) (L.B z)).2.1 _
      · simp only [F, Fin.append_right]
        rw [← (hb.2 z hz τ).2]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  choose Tt hTc hT0 hTe using hsol
  let Qd : Ψ → (Fin n → ℂ) → ℂ := fun τ z => (Matrix.of fun c c' => qt τ z c' ⬝ᵥ Qm z *ᵥ star (qt τ z c)).det
  have hQdc : ∀ τ, ContinuousAt (Qd τ) 0 := by
    intro τ
    have hM : ContinuousAt (fun z => (Matrix.of fun c c' => qt τ z c' ⬝ᵥ Qm z *ᵥ star (qt τ z c) :
        Matrix (Fin k) (Fin k) ℂ)) 0 := by
      refine continuousAt_pi.2 fun c => continuousAt_pi.2 fun c' => ?_
      exact contAt_form _ _ _ (continuousAt_pi.2 fun i => ((continuous_apply i).continuousAt.comp (hqc τ c')))
        (continuousAt_pi.2 fun i => ((continuous_apply i).continuousAt.comp (hqc τ c))) hQc
    have hdc : Continuous (fun N : Matrix (Fin k) (Fin k) ℂ => N.det) := continuous_id.matrix_det
    exact hdc.continuousAt.comp hM
  have hQd0 : ∀ τ, Qd τ 0 = (Matrix.of fun c c' => q τ c' ⬝ᵥ Hb *ᵥ star (q τ c)).det := by
    intro τ
    simp only [Qd, hqt0, hQ0]
  have hstable : ∀ (c : 𝓞 E), ∀ x ∈ AddSubgroup.closure {p | ∃ x : W, (x : Λ) ∈ I ∧ p = per x},
      L.B 0 c x ∈ AddSubgroup.closure {p | ∃ x : W, (x : Λ) ∈ I ∧ p = per x} := by
    intro c x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      refine AddSubgroup.subset_closure ⟨c • x, I.smul_mem c hx, (hact c x).symm⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  have hQpos : ∀ τ, 0 < (Qd τ 0).re := by
    intro τ
    rw [hQd0 τ]
    refine GlobalTheory.T.gram_det_pos_of_semidefinite_transversal g Hb (Submodule.span ℂ {p | ∃ x : W, (x : Λ) ∈ I ∧ p = per x}) k (q τ) hHerm hpos fun l hl => ?_
    refine GlobalTheory.T.eigenComponent_append_independent_span E (Fin g → ℂ) (L.B 0) (σ τ) _ r k v (q τ) hfam hstable (hq τ) ?_ l ?_
    · have := li_of_det (fun i => b τ i 0) (F τ 0) (T τ) (hb.2 0 h0ball τ).1
        (fun i => by rw [hF0 τ]; exact hT τ i) (hdet τ)
      rwa [hF0 τ] at this
    · refine Submodule.span_mono ?_ hl
      exact AddSubgroup.subset_closure
  have hTne : ∀ τ, 0 < ‖(Tt τ 0).det‖ ^ 2 := fun τ => by
    rw [hT0 τ]
    have := norm_pos_iff.2 (hdet τ)
    positivity
  have hdetc : ∀ τ, ContinuousAt (fun z => ‖(Tt τ z).det‖ ^ 2) 0 := by
    intro τ
    have hdc : Continuous (fun N : Matrix (Fin (r + k)) (Fin (r + k)) ℂ => ‖N.det‖ ^ 2) :=
      (continuous_id.matrix_det.norm).pow 2
    exact hdc.continuousAt.comp (hTc τ)
  have hQre : ∀ τ, ContinuousAt (fun z => (Qd τ z).re) 0 := fun τ =>
    Complex.continuous_re.continuousAt.comp (hQdc τ)
  let Φ : (Fin n → ℂ) → ℝ := fun z => ∑ τ, (Real.log (Qd τ z).re - Real.log (‖(Tt τ z).det‖ ^ 2))
  have hΦc : ContinuousAt Φ 0 := by
    refine tendsto_finset_sum _ fun τ _ => ?_
    exact ((hQre τ).log (hQpos τ).ne').sub ((hdetc τ).log (hTne τ).ne')
  set idx : ℕ := (Submodule.span (𝓞 E) (Set.range fun a' => (y a' : Λ))).toAddSubgroup.relIndex I.toAddSubgroup with hidxdef
  have hidx0 : idx ≠ 0 := by
    rw [← hidx]
    exact hfam.2.2
  have hidxpos : (0 : ℝ) < idx := Nat.cast_pos.2 (Nat.pos_of_ne_zero hidx0)
  have hνe : ν = (idx : ℝ) * ∏ τ, ((Qd τ 0).re / ‖(Tt τ 0).det‖ ^ 2) := by
    rw [hνeq, hidx]
    congr 1
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [hQd0 τ, hT0 τ, one_pow, one_mul]
  have hνpos : 0 < ν := by
    rw [hνe]
    exact mul_pos hidxpos (Finset.prod_pos fun τ _ => div_pos (hQpos τ) (hTne τ))
  have hlogν : Real.log ν = Real.log idx + Φ 0 := by
    rw [hνe, Real.log_mul hidxpos.ne' (Finset.prod_ne_zero_iff.2 fun τ _ => (div_pos (hQpos τ) (hTne τ)).ne'),
      Real.log_prod (fun τ _ => (div_pos (hQpos τ) (hTne τ)).ne')]
    congr 1
    exact Finset.sum_congr rfl fun τ _ => Real.log_div (hQpos τ).ne' (hTne τ).ne'
  refine ⟨hνpos, fun ε hε => ?_⟩
  have hev : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (∀ τ, ∀ i, F τ z i = ∑ j, Tt τ z j i • b τ j z) ∧
      (∀ τ, 0 < (Qd τ z).re) ∧ (∀ τ, 0 < ‖(Tt τ z).det‖ ^ 2) ∧ |Φ z - Φ 0| < ε := by
    refine (eventually_all.2 hTe).and ((eventually_all.2 fun τ =>
      (hQre τ).eventually (lt_mem_nhds (hQpos τ))).and ((eventually_all.2 fun τ =>
      (hdetc τ).eventually (lt_mem_nhds (hTne τ))).and ?_))
    have := (hΦc.eventually (Metric.ball_mem_nhds (Φ 0) hε))
    filter_upwards [this] with z hz
    simpa [Real.dist_eq] using hz
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min δ₀ ρ, lt_min hδ₀ hρ, fun w hw hwδ => ?_⟩
  set z := expCover a w with hz
  have hzball : z ∈ Metric.ball (0 : Fin n → ℂ) δ₀ := by
    rw [mem_ball_zero_iff]
    exact hwδ.trans_le (min_le_left _ _)
  obtain ⟨h1, h2, h3, h4⟩ := hball z hzball
  have hwρ : ‖z‖ < ρ := hwδ.trans_le (min_le_right _ _)
  set R := L.riem w hw with hR
  have hfz : ∀ τ, (fun a' => eigComp R.B (σ τ) (R.P (y a' : Λ))) = f τ z := by
    intro τ
    funext a'
    simp only [f]
    rw [(hs (y a')).2.2 w hw]
    rfl
  have hGQ : ∀ τ, (R.gram (F τ z)).det = (R.gram (f τ z)).det * Qd τ z := by
    intro τ
    have hp := fun c => hrep w hw hwρ (qt τ z c)
    choose p hp1 hp2 hp3 using hp
    have hS := GlobalTheory.T.eigenComponent_span_relIndex_criterion E g Λ R I (σ τ) r k (fun a' => (y a' : Λ)) (qt τ z) p hyI (by rw [← hidxdef]; exact hidx0)
      (fun c => ?_) hp1 hp2
    · rw [hfz τ] at hS
      refine hS.trans ?_
      congr 2
      ext c c'
      exact hp3 c (qt τ z c')
    · have hzb : z ∈ Metric.ball (0 : Fin n → ℂ) 1 := expCover_mem_ball L.a_le hw
      have h5 : qt τ z c ∈ Submodule.span ℂ (Set.range fun i => b τ i z) :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [(hb.2 z hzb τ).2] at h5
      exact h5
  have hDG : ∀ τ, ‖(Tt τ z).det‖ ^ 2 * (R.gram fun i => b τ i z).det.re = (R.gram (f τ z)).det.re * (Qd τ z).re := by
    intro τ
    have e1 := GlobalTheory.T.gram_det_mul_normSq_det E g Λ R (r + k) (fun i => b τ i z) (F τ z) (Tt τ z) (h1 τ)
    rw [hGQ τ] at e1
    have e2 := congrArg Complex.re e1
    rw [Complex.mul_re, GlobalTheory.T.gram_det_im_eq_zero E g Λ R r (f τ z), zero_mul, sub_zero, Complex.re_ofReal_mul] at e2
    exact e2.symm
  obtain ⟨hnz, hnzpos⟩ := GlobalTheory.T.nz_eq_nzOf_and_pos E g Λ Ψ R σ I r (fun a' => (y a' : Λ)) hσ (fun x hx y hy => hiso x hx y hy) hyI hyli
    (by rw [← hidxdef]; exact hidx0)
  have hnz2 : R.nz σ I = (∏ τ, (R.gram (f τ z)).det.re) / (idx : ℝ) := by
    rw [hnz, RiemLat.nzOf]
    simp only [hfz]
    rfl
  have hPne : (∏ τ, (R.gram (f τ z)).det.re) ≠ 0 := by
    intro h0
    rw [hnz2, h0, zero_div] at hnzpos
    exact lt_irrefl _ hnzpos
  have hGne : ∀ τ, (R.gram (f τ z)).det.re ≠ 0 := fun τ => (Finset.prod_ne_zero_iff.1 hPne) τ (Finset.mem_univ τ)
  have hlogD : ∀ τ, Real.log (R.gram fun i => b τ i z).det.re =
      Real.log (R.gram (f τ z)).det.re + (Real.log (Qd τ z).re - Real.log (‖(Tt τ z).det‖ ^ 2)) := by
    intro τ
    have e : (R.gram fun i => b τ i z).det.re = (R.gram (f τ z)).det.re * (Qd τ z).re / ‖(Tt τ z).det‖ ^ 2 := by
      rw [← hDG τ, mul_div_cancel_left₀ _ (h3 τ).ne']
    rw [e, Real.log_div (mul_ne_zero (hGne τ) (h2 τ).ne') (h3 τ).ne', Real.log_mul (hGne τ) (h2 τ).ne']
    ring
  have hmain : R.logDet (fun τ i => b τ i z) - Real.log (R.nz σ I) - Real.log ν = Φ z - Φ 0 := by
    rw [hnz2, hlogν, Real.log_div hPne hidxpos.ne', Real.log_prod (fun τ _ => hGne τ), RiemLat.logDet]
    simp only [hlogD, Finset.sum_add_distrib]
    ring
  rw [hmain]
  exact h4
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
