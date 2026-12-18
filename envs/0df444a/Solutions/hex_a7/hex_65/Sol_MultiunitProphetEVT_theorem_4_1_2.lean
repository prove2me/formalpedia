-- Prove2me | solution 2 for MultiunitProphetEVT.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:55:47.542287+00:00
-- url     : https://prove2.me/submissions/d2db8964-d0c0-457d-9507-23946768d04a

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Theorems.hex_9c.hex_fd.Thm_MultiunitProphetEVT_proposition_6_7
import Theorems.hex_0f.hex_83.Thm_MultiunitProphetEVT_proposition_6_8
import Theorems.hex_9b.hex_2e.Thm_MultiunitProphetEVT_proposition_6_9
import Theorems.hex_97.hex_a2.Thm_MultiunitProphetEVT_frechet_prophet
import Theorems.hex_9a.hex_23.Thm_MultiunitProphetEVT_gumbel_prophet_leading
import Theorems.hex_a6.hex_01.Thm_MultiunitProphetEVT_prophet_tendsto_endpoint
import Theorems.hex_4a.hex_71.Thm_MultiunitProphetEVT_lemma_B_1
import Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos
import Theorems.hex_be.hex_ca.Thm_MultiunitProphetEVT_rightEndpoint_of_neg
import Theorems.hex_2f.hex_ad.Thm_MultiunitProphetEVT_not_integrable_of_one_lt
import Theorems.hex_4e.hex_4d.Thm_MultiunitProphetEVT_ce_ratio_gamma_one

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- A ratio limit `g/u → d` gives `g − d u = o(u)`. -/
private lemma isLittleO_of_tendsto_div {g u : ℕ → ℝ} {d : ℝ} (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (hg : Tendsto (fun n => g n / u n) atTop (nhds d)) :
    (fun n => g n - d * u n) =o[atTop] u := by
  rw [isLittleO_iff_tendsto' (hu.mono fun n hn h => absurd h hn)]
  have := hg.sub_const d
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [hu] with n hn
  field_simp

/-- `f ∼ c u`, `g ∼ d u` with `d ≠ 0` gives `f / g → c / d`. -/
private lemma ratio_of_isLittleO {f g u : ℕ → ℝ} {c d : ℝ} (hd : d ≠ 0)
    (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (hf : (fun n => f n - c * u n) =o[atTop] u) (hg : (fun n => g n - d * u n) =o[atTop] u) :
    Tendsto (fun n => f n / g n) atTop (nhds (c / d)) := by
  have key : ∀ (h : ℕ → ℝ) (e : ℝ), (fun n => h n - e * u n) =o[atTop] u →
      Tendsto (fun n => h n / u n) atTop (nhds e) := by
    intro h e he
    have h2 := (he.tendsto_div_nhds_zero).add_const e
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [hu] with n hn
    field_simp
    ring
  have := (key f c hf).div (key g d hg) hd
  refine this.congr' ?_
  filter_upwards [hu] with n hn
  exact div_div_div_cancel_right₀ hn _ _

/-- `f - (a - c·e) = o(e)` with `e → 0` gives `f → a`. -/
private lemma tendsto_of_isLittleO_endpoint {f e : ℕ → ℝ} {a c : ℝ}
    (he : Tendsto e atTop (nhds 0)) (hf : (fun n => f n - (a - c * e n)) =o[atTop] e) :
    Tendsto f atTop (nhds a) := by
  have h1 : Tendsto (fun n => f n - (a - c * e n)) atTop (nhds 0) :=
    hf.trans_tendsto he
  have h2 : Tendsto (fun n => (f n - (a - c * e n)) + (a - c * e n)) atTop
      (nhds (0 + (a - c * 0))) := h1.add (tendsto_const_nhds.sub (he.const_mul c))
  simp only [zero_add, mul_zero, sub_zero, sub_add_cancel] at h2
  exact h2

private lemma topKSum_abs_le {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    |topKSum k x| ≤ ∑ i, |x i| := by
  unfold topKSum
  have hb : ∀ S : {S : Finset (Fin n) // S.card = k}, |∑ i ∈ S.1, x i| ≤ ∑ i, |x i| := by
    intro S
    calc |∑ i ∈ S.1, x i| ≤ ∑ i ∈ S.1, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => abs_nonneg _)
  rcases isEmpty_or_nonempty {S : Finset (Fin n) // S.card = k} with h | h
  · rw [Real.iSup_of_isEmpty, abs_zero]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  · have hbdd : BddAbove (Set.range fun S : {S : Finset (Fin n) // S.card = k} => ∑ i ∈ S.1, x i) :=
      (Set.finite_range _).bddAbove
    rw [abs_le]
    have S0 := h.some
    constructor
    · have := (abs_le.mp (hb S0)).1
      exact this.trans (le_ciSup hbdd S0)
    · exact ciSup_le fun S => (abs_le.mp (hb S)).2

private lemma topKSum_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (n k : ℕ) :
    Integrable (fun x : Fin n → ℝ => topKSum k x) (Measure.pi fun _ : Fin n => μ) := by
  have hmeas : Measurable (fun x : Fin n → ℝ => topKSum k x) := by
    unfold topKSum
    refine Measurable.iSup fun S => ?_
    exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hint : Integrable (fun x : Fin n → ℝ => ∑ i, |x i|) (Measure.pi fun _ : Fin n => μ) :=
    integrable_finsetSum _ (fun i _ => (integrable_eval hmean).abs)
  refine hint.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact topKSum_abs_le k x

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (γ : ℝ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (k : ℕ) (hk : 1 ≤ k) :
    (γ ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop
        (nhds (Real.Gamma k * Real.Gamma ((k : ℝ) + 1) /
            (Real.Gamma ((k : ℝ) + 1 - γ) * Real.Gamma ((k : ℝ) + 1 + γ)) *
          ∑ r ∈ Finset.Icc 1 k,
            Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ)))) ∧
    (γ ∉ Ioc (0 : ℝ) 1 →
      Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop (nhds 1)) ∧
    (γ = 1 →
      Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop
        (nhds ((k : ℝ) / ((k : ℝ) + 1)))) := by
  have hfin : ∀ᶠ n : ℕ in atTop,
      Integrable (fun x : Fin n → ℝ => topKSum k x) (Measure.pi fun _ : Fin n => μ) :=
    Eventually.of_forall fun n => topKSum_integrable μ hmean n k
  have hUpos := U_eventually_pos μ hμ γ hD
  have hUne : ∀ᶠ n : ℕ in atTop, U μ n ≠ 0 := hUpos.mono fun n hn => hn.ne'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun hγ => ?_, fun hγ => ?_, fun hγ => ?_⟩
  · have hce := proposition_6_7 μ hμ hcont γ hγ hD k hk
    have hpr := isLittleO_of_tendsto_div hUne (frechet_prophet μ hμ γ hγ hD k hk)
    have h1γ : (0 : ℝ) < 1 - γ := by linarith [hγ.2]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hG : 0 < Real.Gamma ((k : ℝ) + 1 - γ) := Real.Gamma_pos_of_pos (by linarith [hγ.2])
    have hGk : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk0
    have hG1 : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma ((k : ℝ) + 1 + γ) := Real.Gamma_pos_of_pos (by linarith [hγ.1])
    have hd : Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) ≠ 0 := by positivity
    have := ratio_of_isLittleO hd hUne hce hpr
    convert this using 2
    rw [(lemma_B_1 γ hγ).2.2 k hk]
    field_simp
  · -- γ ≤ 0 (γ > 1 is impossible with a finite mean)
    have hcases : γ < 0 ∨ γ = 0 ∨ 1 < γ := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hγ
      rcases hγ with h | h
      · rcases h.lt_or_eq with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h)
    rcases hcases with hneg | hzero | hbig
    · obtain ⟨xs, hxs0, hxs, hUlim⟩ := rightEndpoint_of_neg μ hμ γ hneg hD
      have hce := (proposition_6_8 μ hμ hcont γ hneg hD xs hxs k hk).1
      have he : Tendsto (fun n : ℕ => xs - U μ n) atTop (nhds 0) := by
        have := (tendsto_const_nhds (x := xs)).sub hUlim
        rwa [sub_self] at this
      have h2 := prophet_tendsto_endpoint μ hμ xs hxs k
      have := hce.div h2 (by positivity)
      rwa [div_self (by positivity)] at this
    · subst hzero
      have hce := proposition_6_9 μ hμ hcont hD k hk
      have hpr' := isLittleO_of_tendsto_div hUne (gumbel_prophet_leading μ hμ hD k)
      have := ratio_of_isLittleO (c := (k : ℝ)) (d := (k : ℝ)) hk0.ne' hUne hce hpr'
      rwa [div_self hk0.ne'] at this
    · exact absurd hmean (not_integrable_of_one_lt μ hμ γ hbig hD)
  · subst hγ
    exact ce_ratio_gamma_one μ hμ hcont hmean hD k hk
