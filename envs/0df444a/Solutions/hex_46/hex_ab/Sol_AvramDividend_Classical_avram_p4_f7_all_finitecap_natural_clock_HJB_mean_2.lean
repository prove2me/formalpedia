-- Prove2me | solution 2 for AvramDividend.Classical.avram_p4_f7_all_finitecap_natural_clock_HJB_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:31:18.584509+00:00
-- url     : https://prove2.me/submissions/5564bbb3-9f74-41d5-8d13-04f743799e88

import Mathlib
import Theorems.hex_e8.hex_d7.Thm_AvramDividend_Classical_avram_p4_e_localise_original_finite_realcap_invariant_all_times
import Theorems.hex_ed.hex_eb.Thm_AvramDividend_Classical_avram_pj_workerC_subordinate_clock_bounded_by_horizon_and_ruin
import Theorems.hex_87.hex_d2.Thm_AvramDividend_Classical_avram_jump6_finitecap_original_stopped_reward_integrable
import Theorems.hex_f6.hex_fe.Thm_AvramDividend_Classical_avram_p4_e_localise_original_exact_stopped_W_Term_nonnegative_all_branches
import Theorems.hex_4d.hex_b2.Thm_AvramDividend_Classical_avram_p4_f_assembly_original_stopped_cash_nonnegative_from_dividend_measure
import Theorems.hex_63.hex_50.Thm_AvramDividend_Classical_avram_locmoll_rightCont_levy_same_paths
import Theorems.hex_22.hex_09.Thm_AvramDividend_Classical_avram_locmoll_stopped_dividend_strategy_min
import Theorems.hex_83.hex_74.Thm_AvramDividend_Classical_avram_locmoll_frozen_dividend_measure_prefix
import Theorems.hex_13.hex_c4.Thm_AvramDividend_Classical_avram_locmoll_shifted_frozen_strategy
import Theorems.hex_8c.hex_9a.Thm_AvramDividend_Classical_avram_locmoll_positive_part_generator_uniform_upper
import Theorems.hex_cb.hex_1a.Thm_AvramDividend_Classical_avram_f6_original_finitecap_admissible_upperstrip_expected_zero
import Theorems.hex_78.hex_97.Thm_AvramDividend_Classical_avram_locmoll_finite_cap_clip_candidate
import Theorems.hex_16.hex_24.Thm_AvramDividend_Classical_avram_locmoll_upper_strip_smooth_sandwich
import Theorems.hex_a4.hex_5f.Thm_AvramDividend_Classical_avram_locmoll_uniform_buffer_band_clocks
import Theorems.hex_64.hex_1e.Thm_AvramDividend_Classical_avram_locmoll_band_physical_ito_ledger_unsigned
import Theorems.hex_46.hex_48.Thm_AvramDividend_Classical_avram_locmoll_shifted_band_generator_occupation_bound
import Theorems.hex_ec.hex_23.Thm_AvramDividend_Classical_avram_locmoll_finite_shifted_terminal_error
import Theorems.hex_ee.hex_95.Thm_AvramDividend_Classical_avram_gfinite56_cap_fraction_cutoff_tendsto
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
/-- Remove the upper clipping strip and the lower capital buffer in succession. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermMeas : AEStronglyMeasurable Term P)
    (hCashI : Integrable Cash P)
    (hFinite : C ≠ ⊤) :
    (∫ ω, Term ω + Cash ω ∂P) ≤ w x := by
  letI : IsProbabilityMeasure P := X.isProbability
  let c := C.toReal
  have hc : 0 < c := ENNReal.toReal_pos hC.ne' hFinite
  have hCeq : ENNReal.ofReal c = C := ENNReal.ofReal_toReal hFinite
  have hxcap : x ≤ c := (ENNReal.ofReal_le_ofReal_iff hc.le).mp (hCeq ▸ hxc)
  have hDc : IsAdmissibleLe X x (ENNReal.ofReal c) D := by rwa [hCeq]
  have hcap := avram_p4_e_localise_original_finite_realcap_invariant_all_times X x c hc.le
    (by rwa [hCeq]) D hDc
  have hDtop : IsAdmissibleLe X x ⊤ D := ⟨hD.1,fun _ _ _ => le_top⟩
  obtain ⟨hτle,hτruin⟩ := avram_pj_workerC_subordinate_clock_bounded_by_horizon_and_ruin
    X x C D hD n hn τ τ hτeq (fun _ => le_rfl)
  have hI := avram_jump6_finitecap_original_stopped_reward_integrable X x C hFinite hxc
    D hD q hq.le w hw_cont hw_neg n hn τ hτeq hτstop W Cash Term hW hCash hTerm
  have hTN := avram_p4_e_localise_original_exact_stopped_W_Term_nonnegative_all_branches
    X hBV w C hC hw0 hw_cont hw_neg hw_smooth hw_grad x hxc D hD q τ W Term hW hTerm
  have hCN := avram_p4_f_assembly_original_stopped_cash_nonnegative_from_dividend_measure
    X q x D τ Cash hCash
  let F : Ω → ℝ := fun ω => Term ω+Cash ω
  have hFN : 0 ≤ᵐ[P] F := Eventually.of_forall (fun ω => add_nonneg (hTN ω) (hCN ω))
  let L := ∫⁻ ω, ENNReal.ofReal (F ω) ∂P
  obtain ⟨Y,hYX,hYc,hYσ,hYν,hY⟩ := avram_locmoll_rightCont_levy_same_paths X hX
  have hYBV : ¬ Y.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hYσ,hYν] using hBV
  have hsm : ContDiffOn ℝ 2 w (Ioo 0 c) := hw_smooth.mono (fun y hy =>
    ⟨hy.1, hCeq ▸ (ENNReal.ofReal_lt_ofReal_iff hc).2 hy.2⟩)
  have hYgen : ∀ y ∈ Ioo (0:ℝ) c, Y.GeneratorIntegrable w y ∧ Y.generator w y-q*w y≤0 := by
    intro y hy
    have h := hw_gen y hy.1 (hCeq ▸ (ENNReal.ofReal_lt_ofReal_iff hc).2 hy.2)
    simpa only [SpectrallyNegativeLevy.GeneratorIntegrable,
      SpectrallyNegativeLevy.generator,hYσ,hYc,hYν] using h
  have hgrad : ∀ y ∈ Ioo (0:ℝ) c, 1 ≤ deriv w y := fun y hy =>
    hw_grad y hy.1 (hCeq ▸ (ENNReal.ofReal_lt_ofReal_iff hc).2 hy.2)
  let E : ℝ≥0 → Ω → ℝ := fun t ω => D (min t (τ ω)) ω
  obtain ⟨hE,hEpre,hEpost⟩ :=
    avram_locmoll_stopped_dividend_strategy_min 𝓕 D hD.1.1 τ hτstop
  have hτYstop : IsStoppingTime 𝓕.rightCont.rightCont (fun ω => (τ ω : WithTop ℝ≥0)) := by
    simpa only [Filtration.rightCont_self] using hτstop
  have hEq : ∀ ω t, t ≤ τ ω → E t ω = D t ω :=
    fun ω t ht => by simp [E,min_eq_left ht]
  have hR : ∀ ω, rightLimit E (τ ω) ω = E (τ ω) ω := by
    intro ω
    rw [hEpost ω _ le_rfl,hEq ω _ le_rfl]
  have hMeasure : ∀ ω, (dividendMeasure E ω).restrict (Ico 0 (τ ω : ℝ)) =
      (dividendMeasure D ω).restrict (Ico 0 (τ ω : ℝ)) :=
    fun ω => avram_locmoll_frozen_dividend_measure_prefix 𝓕 𝓕.rightCont D E
      hD.1.1 hE ω (τ ω) (hEq ω)
  obtain ⟨K,hK,hl⟩ := avram_locmoll_positive_part_generator_uniform_upper Y q (c/2) hq.le
    (by linarith)
  let a (j : ℕ) := c * (((j+1:ℕ):ℝ)/((j+2:ℕ):ℝ))
  let b (j : ℕ) := (a j+c)/2
  let O (j : ℕ) := ∫ ω, ∫ t in Ioo (0:ℝ) (n:ℝ),
    if a j < riskProcess X x D t.toNNReal ω then (1:ℝ) else 0 ∂volume ∂P
  have ha (j : ℕ) : 0 ≤ a j ∧ a j < c := by
    refine ⟨by dsimp [a]; positivity,?_⟩
    dsimp [a]
    have hlt : (((j+1:ℕ):ℝ)/((j+2:ℕ):ℝ)) < 1 := by
      apply (div_lt_one (by positivity)).2
      push_cast
      linarith
    simpa using mul_lt_mul_of_pos_left hlt hc
  have hb (j : ℕ) : c/2 ≤ b j ∧ a j < b j ∧ b j < c := by
    dsimp [b]
    have h := ha j
    exact ⟨by linarith [h.1],by linarith [h.2],by linarith [h.2]⟩
  let η (j : ℕ) := w c-c-(w (b j)-b j)
  have hOc : Tendsto O atTop (𝓝 0) := by
    simpa only [O,a,c] using avram_f6_original_finitecap_admissible_upperstrip_expected_zero
      X hBV x C hC hFinite hxc D hD n hn
  have hbound (j : ℕ) : L ≤ ENNReal.ofReal (w x+η j+K*O j) := by
    obtain ⟨V,hVs,hVm,hVn,hVz,hVsec,hVleft,hVgen⟩ :=
      avram_locmoll_finite_cap_clip_candidate Y q hq.le w c (b j) hc (hb j).1
        (hb j).2.2 hw0 hw_cont hw_neg hsm hYgen hgrad K hK hl
    have hη : 0 ≤ η j := by
      have h := hVleft x hxcap
      dsimp [η]
      linarith [h.1,h.2]
    have hsmall (e : ℝ) (he : 0 < e) (heb : a j+e ≤ b j) :
        L ≤ ENNReal.ofReal (V (x+e)+e+η j+K*O j) := by
      obtain ⟨hAdm,hτY,hfloor⟩ :=
        avram_locmoll_shifted_frozen_strategy X Y hYX x e hx.le he D hD.1 τ hτruin
          E hE (fun _ _ => rfl) hEpre hEpost
      obtain ⟨g,hg,hNonneg,hZero,hGrad,hGen,hSec,hLoss,hSand⟩ :=
        avram_locmoll_upper_strip_smooth_sandwich Y q V (b j) K hK hVm hVn hVz
          hVsec hVs (fun y hy => (hVgen y hy).2) e he
      obtain ⟨R,θ,hRgt,hθτ,hprefix,hstop,hev⟩ :=
        avram_locmoll_uniform_buffer_band_clocks Y (x+e) E hE (n:ℝ≥0) τ hτle hτYstop
          e he (by linarith) hfloor
      have hx' : 0 < x+e := by linarith
      let Cash' (k : ℕ) (ω : Ω) := (∫⁻ t in paymentTimes (ruinTime Y (x+e) E ω) ∩
        Iic (θ k ω : ℝ), ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure E ω)).toReal
      let Term' (k : ℕ) (ω : Ω) := Real.exp (-(q*(θ k ω : ℝ))) *
        g (if θ k ω = 0 ∨ (θ k ω : ℝ≥0∞) < ruinTime Y (x+e) E ω then
          x+e+Y.X (θ k ω) ω-rightLimit E (θ k ω) ω
          else riskProcess Y (x+e) E (θ k ω) ω)
      let G (k : ℕ) (ω : Ω) := ∫ t in Ioc (0:ℝ) (θ k ω:ℝ),
        Real.exp (-(q*t)) *
          (Y.generator g (Function.leftLim
            (fun s : ℝ≥0 => x+e+Y.X s ω-rightLimit E s ω) t.toNNReal) -
          q*g (Function.leftLim
            (fun s : ℝ≥0 => x+e+Y.X s ω-rightLimit E s ω) t.toNNReal))
      let A (k : ℕ) (ω : Ω) := ENNReal.ofReal (Term' k ω+Cash' k ω+η j)
      have hθH (k : ℕ) (ω : Ω) : θ k ω ≤ (n:ℝ≥0) := (hθτ k ω).trans (hτle ω)
      have hledger (k : ℕ) := avram_locmoll_band_physical_ito_ledger_unsigned
        Y hY hYBV q hq ⊤ (by simp) (x+e) hx' le_top E hAdm (n:ℝ) (by positivity)
        e (R k) he (by linarith) (hRgt k) (θ k)
        (fun ω => by simpa using hθH k ω) (hprefix k) (hstop k)
        g hg hNonneg hZero hGrad hSec hLoss
      have hAm (k : ℕ) : AEMeasurable (A k) P := by
        obtain ⟨hCi,hTi,_,_⟩ := hledger k
        exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((hTi.add hCi).add (integrable_const (η j))).aestronglyMeasurable.aemeasurable
      have hBudget (k : ℕ) : (∫⁻ ω, A k ω ∂P) ≤ ENNReal.ofReal (V (x+e)+e+η j+K*O j) := by
        obtain ⟨hCi,hTi,hGi,M,hMi,hM0,hIto⟩ := hledger k
        have hGbound : (∫ ω, G k ω ∂P) ≤ K*O j := by
          have h := avram_locmoll_shifted_band_generator_occupation_bound
            X Y hYX x e q hq.le D E hD.1.1 hAdm n (θ k) (hθH k)
            (fun ω t ht => hEq ω t (ht.trans (hθτ k ω))) e (R k) he
            (by linarith [hRgt k]) (hprefix k) g hg hZero (a j+e) K hK
            (fun y hy => by
              have h := (hGen y hy).2
              by_cases hy' : y ≤ a j+e
              · simpa [hy',hy'.trans heb] using h
              · rw [if_neg hy']
                by_cases hy'' : y ≤ b j
                · rw [if_pos hy''] at h; exact h.trans hK
                · simpa [hy''] using h) hGi
          simpa only [G,O,add_sub_cancel_right] using h
        have hAI : Integrable (fun ω => Term' k ω+Cash' k ω+η j) P :=
          (hTi.add hCi).add (integrable_const _)
        have hAN : 0 ≤ᵐ[P] (fun ω => Term' k ω+Cash' k ω+η j) :=
          Eventually.of_forall (fun ω => add_nonneg
            (add_nonneg (mul_nonneg (Real.exp_pos _).le (hNonneg _)) ENNReal.toReal_nonneg) hη)
        have hmean : (∫ ω, Term' k ω+Cash' k ω+η j ∂P) ≤
            g (x+e)+e+η j+ (∫ ω, G k ω ∂P) := by
          have h := integral_mono_ae hAI
            (((integrable_const (g (x+e)+e+η j)).add hMi).add hGi) (by
              filter_upwards [hIto] with ω hω
              change Term' k ω+Cash' k ω ≤ g (x+e)+e+M ω+G k ω at hω
              change Term' k ω+Cash' k ω+η j ≤ g (x+e)+e+η j+M ω+G k ω
              linarith)
          have hconst : Integrable (fun _ : Ω => g (x+e)+e+η j) P := integrable_const _
          have hGi' : Integrable (G k) P := hGi
          change (∫ ω, Term' k ω+Cash' k ω+η j ∂P) ≤
            ∫ ω, (g (x+e)+e+η j+M ω)+G k ω ∂P at h
          have hsum := integral_add (hconst.add hMi) hGi'
          change (∫ ω, (g (x+e)+e+η j+M ω)+G k ω ∂P) =
            (∫ ω, g (x+e)+e+η j+M ω ∂P)+(∫ ω, G k ω ∂P) at hsum
          have hsum' := integral_add hconst hMi
          change (∫ ω, g (x+e)+e+η j+M ω ∂P) =
            (∫ _ : Ω, g (x+e)+e+η j ∂P)+(∫ ω, M ω ∂P) at hsum'
          rw [hsum,hsum',integral_const,hM0] at h
          simpa using h
        change (∫⁻ ω, ENNReal.ofReal (Term' k ω+Cash' k ω+η j) ∂P) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal hAI hAN]
        exact ENNReal.ofReal_le_ofReal (hmean.trans (by linarith [hGbound,(hSand (x+e)).2]))
      have hDom (ω : Ω) : ENNReal.ofReal (F ω) ≤ liminf (fun k => A k ω) atTop := by
        let B := Real.exp (-(q*(τ ω : ℝ))) *
          g (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime Y (x+e) E ω then
            x+e+Y.X (τ ω) ω-rightLimit E (τ ω) ω
            else riskProcess Y (x+e) E (τ ω) ω) +
          (∫⁻ t in paymentTimes (ruinTime Y (x+e) E ω) ∩ Iic (τ ω : ℝ),
            ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure E ω)).toReal+η j
        have hEqB : (fun k => A k ω) =ᶠ[atTop] fun _ => ENNReal.ofReal B := by
          filter_upwards [hev ω] with k hk
          simp only [A,Term',Cash',B,hk]
        rw [liminf_congr hEqB,liminf_const]
        apply ENNReal.ofReal_le_ofReal
        have h := avram_locmoll_finite_shifted_terminal_error X Y hYX x e q hq.le w g
          c (η j) hη (fun y hy => by
            have hs := (hSand (y+e)).1
            rw [show y+e-e=y by ring] at hs
            have hv := (hVleft y hy).2
            change w y-V y ≤ η j at hv
            linarith) D E hDtop hAdm τ (fun ω => hcap ω (τ ω))
          hτruin hτY hEq hR hMeasure hjump ω
        simpa only [F,B,hTerm,hW,hCash] using h
      exact (lintegral_mono hDom).trans ((lintegral_liminf_le' hAm).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall hBudget)))
    have hVc : ContinuousAt V x := (hVs.continuousOn x hx).continuousAt (Ioi_mem_nhds hx)
    have ht0 : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hxt : Tendsto (fun e : ℝ => x+e) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add ht0
    have hlim : Tendsto (fun e : ℝ => ENNReal.ofReal (V (x+e)+e+η j+K*O j))
        (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (V x+η j+K*O j))) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((hVc.tendsto.comp hxt).add ht0).add_const (η j)).add_const (K*O j))
    have hB : L ≤ ENNReal.ofReal (V x+η j+K*O j) := by
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds
        (show (0:ℝ)<b j-a j by linarith [(hb j).2.1]))] with e he he'
      have he'' : e < b j-a j := he'
      exact hsmall e he (by linarith)
    exact hB.trans (ENNReal.ofReal_le_ofReal (by linarith [(hVleft x hxcap).1]))
  have hac : Tendsto a atTop (𝓝 c) := avram_gfinite56_cap_fraction_cutoff_tendsto c
  have hbc : Tendsto b atTop (𝓝 c) := by
    simpa [b] using (hac.add_const c).div_const 2
  have hwc : ContinuousAt w c := (hw_cont c hc.le).continuousAt (Ici_mem_nhds hc)
  have hηc : Tendsto η atTop (𝓝 0) := by
    simpa [η] using (tendsto_const_nhds (x := w c-c)).sub ((hwc.tendsto.comp hbc).sub hbc)
  have hlim : Tendsto (fun j => ENNReal.ofReal (w x+η j+K*O j)) atTop
      (𝓝 (ENNReal.ofReal (w x))) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.add hηc).add (hOc.const_mul K))
  have hL : L ≤ ENNReal.ofReal (w x) := ge_of_tendsto hlim (Eventually.of_forall hbound)
  have hwx : 0 ≤ w x := by
    obtain ⟨V,_,_,hn,_,_,hl,_⟩ := avram_locmoll_finite_cap_clip_candidate
      Y q hq.le w c (b 0) hc (hb 0).1 (hb 0).2.2 hw0 hw_cont hw_neg
      hsm hYgen hgrad K hK hl
    exact (hn x).trans (hl x hxcap).1
  change (∫⁻ ω, ENNReal.ofReal (F ω) ∂P) ≤ _ at hL
  rw [← ofReal_integral_eq_lintegral_ofReal hI hFN] at hL
  exact (ENNReal.ofReal_le_ofReal_iff hwx).mp hL
