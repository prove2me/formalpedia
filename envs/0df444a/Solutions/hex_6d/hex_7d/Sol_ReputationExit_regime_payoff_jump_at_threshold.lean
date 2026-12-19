-- Prove2me | solution 1 for ReputationExit.regime_payoff_jump_at_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:25:36.09219+00:00
-- url     : https://prove2.me/submissions/3c922523-b44e-4205-a261-1dd1f7a373ee

import Theorems.hex_dc.hex_eb.Thm_ReputationExit_deterrence_iff_affordable_normal_normal
import Theorems.hex_59.hex_42.Thm_ReputationExit_stackelberg_payoff_dichotomy_normal_normal

set_option autoImplicit false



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



namespace ReputationExit.RPJAux

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory NNReal

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ cbar ∈ Set.Ioo 0 cmax, kappa cbar = 1 ∧ ∀ mu ∈ Set.Ioo (0 : ℝ) 1,
      (1 / (1 + cbar) < mu →
        ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
          let G : RegimeGame :=
            ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
          ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
      (mu ≤ 1 / (1 + cbar) →
        ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
          let G : RegimeGame :=
            ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
          ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) := by
  obtain ⟨hcont, hmono, h0, h1⟩ := hκ
  obtain ⟨cbar, hcb, hk⟩ : ∃ cbar ∈ Set.Icc 0 cmax, kappa cbar = 1 :=
    intermediate_value_Icc hcmax.le hcont ⟨by rw [h0]; norm_num, h1.le⟩
  have hcbar : cbar ∈ Set.Ioo 0 cmax := by
    refine ⟨lt_of_le_of_ne hcb.1 ?_, lt_of_le_of_ne hcb.2 ?_⟩
    · rintro rfl; rw [h0] at hk; norm_num at hk
    · rintro rfl; linarith
  refine ⟨cbar, hcbar, hk, fun mu hmu => ⟨fun hμ => ?_, fun hμ => ?_⟩⟩
  · have hD := (stackelberg_payoff_dichotomy_normal_normal cmax hcmax kappa mu
      ⟨hcont, hmono, h0, h1⟩ hmu w hw).1
    exact hD ((DSTAux.afford_iff cmax kappa hmono mu hmu.1 cbar hcbar hk).2 hμ)
  · have hD := (stackelberg_payoff_dichotomy_normal_normal cmax hcmax kappa mu
      ⟨hcont, hmono, h0, h1⟩ hmu w hw).2
    refine hD (fun c hc hcμ => ?_)
    have hle : cbar ≤ c := by
      have h2 : 1 / (1 + c) ≤ 1 / (1 + cbar) := le_trans hcμ hμ
      rw [div_le_div_iff₀ (by linarith [hc.1]) (by linarith [hcbar.1])] at h2
      linarith
    have := hmono.monotoneOn hcb hc hle
    linarith

end ReputationExit.RPJAux


open MeasureTheory Set Filter Topology ProbabilityTheory NNReal ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ cbar ∈ Set.Ioo 0 cmax, kappa cbar = 1 ∧ ∀ mu ∈ Set.Ioo (0 : ℝ) 1,
      (1 / (1 + cbar) < mu →
        ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
          let G : RegimeGame :=
            ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
          ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
      (mu ≤ 1 / (1 + cbar) →
        ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
          let G : RegimeGame :=
            ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
          ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) :=
  ReputationExit.RPJAux.main cmax hcmax kappa hκ w hw
