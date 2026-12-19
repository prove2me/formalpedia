-- Prove2me | solution 1 for ReputationExit.cstar_zero_survival_dichotomy_normal_normal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:32:19.921308+00:00
-- url     : https://prove2.me/submissions/41a7b107-04af-4387-a596-366b5c8e7563

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Theorems.hex_dc.hex_eb.Thm_ReputationExit_deterrence_iff_affordable_normal_normal
import Theorems.hex_95.hex_2d.Thm_ReputationExit_cstar_zero_survival_bounds
import Theorems.hex_28.hex_33.Thm_ReputationExit_assumption_3_normal_normal
import Theorems.hex_93.hex_69.Thm_ReputationExit_commitment_set_nonempty_normal_normal

set_option autoImplicit false



namespace ReputationExit.GVAux

open MeasureTheory ProbabilityTheory NNReal Real

lemma gauss_sq_integrable (mu : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Integrable (fun θ => (θ - mu) ^ 2 * gaussianPDFReal mu v θ) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * v)) (by positivity)
    (s := 2) (by norm_num)).comp_sub_right mu
  have h2 := h.const_mul (√(2 * π * v))⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun θ => ?_)
  simp only [gaussianPDFReal]
  rw [show ((θ - mu) ^ (2 : ℝ)) = (θ - mu) ^ 2 by norm_cast]
  have : -(1 / (2 * (v : ℝ))) * (θ - mu) ^ 2 = -(θ - mu) ^ 2 / (2 * v) := by field_simp
  rw [this]; ring

lemma gauss_var (mu : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    ∫ θ, (θ - mu) ^ 2 * gaussianPDFReal mu v θ = v := by
  have h1 := integral_gaussianReal_eq_integral_smul (μ := mu) hv (f := fun θ => (θ - mu) ^ 2)
  have h2 : Var[id; gaussianReal mu v] = ∫ θ, (θ - mu) ^ 2 ∂gaussianReal mu v := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [variance_id_gaussianReal] at h2
  rw [h2, h1]
  congr 1; funext θ; rw [smul_eq_mul, mul_comm]

end ReputationExit.GVAux



namespace ReputationExit.DSTAux

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- The affordability condition of p. 22 in closed form. -/
theorem afford_iff (cmax : ℝ) (kappa : ℝ → ℝ)
    (hmono : StrictMonoOn kappa (Set.Icc 0 cmax)) (mu : ℝ) (hmu : 0 < mu)
    (cbar : ℝ) (hcbar : cbar ∈ Set.Ioo 0 cmax) (hk : kappa cbar = 1) :
    (∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) ↔ 1 / (1 + cbar) < mu := by
  have hcb : cbar ∈ Set.Icc 0 cmax := ⟨hcbar.1.le, hcbar.2.le⟩
  constructor
  · rintro ⟨c1, hc1, hμ, hκ1⟩
    have hlt : c1 < cbar := by
      by_contra h
      push Not at h
      have := hmono.monotoneOn hcb hc1 h
      linarith
    have : 1 / (1 + cbar) < 1 / (1 + c1) :=
      one_div_lt_one_div_of_lt (by linarith [hc1.1]) (by linarith)
    linarith
  · intro h
    have hgt : 1 / mu - 1 < cbar := by
      rw [div_lt_iff₀ (by linarith [hcbar.1])] at h
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hmu]
      linarith
    set m : ℝ := max 0 (1 / mu - 1) with hm
    have hmc : m < cbar := max_lt hcbar.1 hgt
    set c1 : ℝ := (m + cbar) / 2 with hc1
    have hc10 : 0 ≤ c1 := by
      have := le_max_left 0 (1 / mu - 1); rw [hc1]; linarith
    have hc1b : c1 < cbar := by rw [hc1]; linarith
    have hc1m : 1 / mu - 1 < c1 := by
      have := le_max_right 0 (1 / mu - 1); rw [hc1]; linarith
    refine ⟨c1, ⟨hc10, by linarith [hcbar.2]⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ (by linarith)]
      have : 1 / mu < 1 + c1 := by linarith
      rw [div_lt_iff₀ hmu] at this
      linarith
    · have := hmono ⟨hc10, by linarith [hcbar.2]⟩ hcb hc1b
      linarith

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ cbar ∈ Set.Ioo 0 cmax, kappa cbar = 1 ∧
      ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        ((∀ c ∈ G.cstarZero, 1 / (1 + c) < mu) ↔ 1 / (1 + cbar) < mu) := by
  obtain ⟨hcont, hmono, h0, h1⟩ := hκ
  obtain ⟨cbar, hcb, hk⟩ : ∃ cbar ∈ Set.Icc 0 cmax, kappa cbar = 1 :=
    intermediate_value_Icc hcmax.le hcont ⟨by rw [h0]; norm_num, h1.le⟩
  have hcbar : cbar ∈ Set.Ioo 0 cmax := by
    refine ⟨lt_of_le_of_ne hcb.1 ?_, lt_of_le_of_ne hcb.2 ?_⟩
    · rintro rfl; rw [h0] at hk; norm_num at hk
    · rintro rfl; linarith
  obtain ⟨τbar, hτ, H⟩ :=
    deterrence_iff_affordable_normal_normal cmax hcmax kappa mu ⟨hcont, hmono, h0, h1⟩ hκ' hmu w hw
  refine ⟨cbar, hcbar, hk, τbar, hτ, fun τ hτ' => ?_⟩
  exact (H τ hτ').trans (afford_iff cmax kappa hmono mu hmu.1 cbar hcbar hk)

end ReputationExit.DSTAux



namespace ReputationExit.SVNAux

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory NNReal

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ cbar ∈ Set.Ioo 0 cmax, kappa cbar = 1 ∧
      (1 / (1 + cbar) < mu → ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        G.cstarZero.Nonempty ∧
          ∀ c ∈ G.cstarZero, 1 - ε < ∫ θ in Set.Ici (1 / (1 + c)), G.p θ) ∧
      (mu < 1 / (1 + cbar) → ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        G.cstarZero.Nonempty ∧
          ∀ c ∈ G.cstarZero, ∫ θ in Set.Ici (1 / (1 + c)), G.p θ < ε) := by
  obtain ⟨hcont, hmono, h0, h1⟩ := hκ
  obtain ⟨cbar, hcb, hk⟩ : ∃ cbar ∈ Set.Icc 0 cmax, kappa cbar = 1 :=
    intermediate_value_Icc hcmax.le hcont ⟨by rw [h0]; norm_num, h1.le⟩
  have hcbar : cbar ∈ Set.Ioo 0 cmax := by
    refine ⟨lt_of_le_of_ne hcb.1 ?_, lt_of_le_of_ne hcb.2 ?_⟩
    · rintro rfl; rw [h0] at hk; norm_num at hk
    · rintro rfl; linarith
  -- facts valid for every positive variance
  have hgame : ∀ τ : ℝ, 0 < τ →
      let G : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
      G.CostStanding ∧ (∀ ς ∈ Set.Ioo (0 : ℝ) 1, G.Assumption3 ς) ∧
        Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ) ∧ G.variance = τ ∧ G.cstarZero.Nonempty := by
    intro τ hτ G
    have hv : τ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hτ).ne'
    refine ⟨⟨hcont, hmono, h0, h1⟩,
      fun ς hς => assumption_3_normal_normal cmax hcmax kappa mu hmu τ.toNNReal w hv hw ς hς.1,
      GVAux.gauss_sq_integrable mu τ.toNNReal hv, ?_,
      (commitment_set_nonempty_normal_normal cmax hcmax kappa mu ⟨hcont, hmono, h0, h1⟩ hκ' hmu
        τ.toNNReal w hv hw).2⟩
    show ∫ θ, (θ - mu) ^ 2 * gaussianPDFReal mu τ.toNNReal θ = τ
    rw [GVAux.gauss_var mu τ.toNNReal hv, Real.coe_toNNReal _ hτ.le]
  refine ⟨cbar, hcbar, hk, fun hμ ε hε => ?_, fun hμ ε hε => ?_⟩
  · obtain ⟨c1, hc1, hc1μ, hκ1⟩ := (DSTAux.afford_iff cmax kappa hmono mu hmu.1 cbar hcbar hk).2 hμ
    set η : ℝ := mu - 1 / (1 + c1) with hη
    have hηpos : 0 < η := by rw [hη]; linarith
    have hk1 : 0 < 1 - kappa c1 := by linarith
    refine ⟨min (η ^ 2 / 2) (ε * η ^ 2 * (1 - kappa c1) / 4), by positivity, fun τ hτ => ?_⟩
    have hτ1 : τ < η ^ 2 / 2 := lt_of_lt_of_le hτ.2 (min_le_left _ _)
    have hτ2 : τ < ε * η ^ 2 * (1 - kappa c1) / 4 := lt_of_lt_of_le hτ.2 (min_le_right _ _)
    obtain ⟨hcs, hA3, hvar, hvareq, hne⟩ := hgame τ hτ.1
    refine ⟨hne, fun c hc => ?_⟩
    have hb := (cstar_zero_survival_bounds _ hcs 1 one_pos hA3 hvar).1 c1 hc1 hκ1 η hηpos
      (by rw [hη]; simp) (by rw [hvareq]; exact hτ1.le) c hc
    rw [hvareq] at hb
    have hη2 : 0 < η ^ 2 * (1 - kappa c1) := by positivity
    have : 2 * τ / (η ^ 2 * (1 - kappa c1)) < ε := by
      rw [div_lt_iff₀ hη2]; nlinarith
    have hb' : 1 - ∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu τ.toNNReal θ <
        ε := lt_of_le_of_lt hb this
    show 1 - ε < ∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu τ.toNNReal θ
    linarith
  · set η : ℝ := 1 / (1 + cbar) - mu with hη
    have hηpos : 0 < η := by rw [hη]; linarith
    refine ⟨ε * η ^ 2, by positivity, fun τ hτ => ?_⟩
    obtain ⟨hcs, hA3, hvar, hvareq, hne⟩ := hgame τ hτ.1
    refine ⟨hne, fun c hc => ?_⟩
    have hgap : ∀ c' ∈ Set.Icc 0 cmax, kappa c' < 1 → mu + η ≤ 1 / (1 + c') := by
      intro c' hc' hκc'
      have hlt : c' < cbar := by
        by_contra hn
        push Not at hn
        have := hmono.monotoneOn hcb hc' hn
        linarith
      have : 1 / (1 + cbar) < 1 / (1 + c') :=
        one_div_lt_one_div_of_lt (by linarith [hc'.1]) (by linarith)
      rw [hη]; linarith
    have hb := (cstar_zero_survival_bounds _ hcs 1 one_pos hA3 hvar).2 η hηpos hgap c hc
    rw [hvareq] at hb
    have : τ / η ^ 2 < ε := by
      rw [div_lt_iff₀ (by positivity)]; linarith [hτ.2]
    exact lt_of_le_of_lt hb this

end ReputationExit.SVNAux


open MeasureTheory Set Filter Topology ProbabilityTheory NNReal ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ cbar ∈ Set.Ioo 0 cmax, kappa cbar = 1 ∧
      (1 / (1 + cbar) < mu → ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        G.cstarZero.Nonempty ∧
          ∀ c ∈ G.cstarZero, 1 - ε < ∫ θ in Set.Ici (1 / (1 + c)), G.p θ) ∧
      (mu < 1 / (1 + cbar) → ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        G.cstarZero.Nonempty ∧
          ∀ c ∈ G.cstarZero, ∫ θ in Set.Ici (1 / (1 + c)), G.p θ < ε) :=
  ReputationExit.SVNAux.main cmax hcmax kappa mu hκ hκ' hmu w hw
