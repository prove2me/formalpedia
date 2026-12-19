-- Prove2me | solution 1 for ReputationExit.regime_no_deterrence_monotone_strength
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:20:04.594338+00:00
-- url     : https://prove2.me/submissions/b8ca2ed3-ec71-40e8-9a38-a1da37215d62

import Theorems.hex_dc.hex_eb.Thm_ReputationExit_deterrence_iff_affordable_normal_normal
import Theorems.hex_5e.hex_96.Thm_ReputationExit_regime_no_deterrence_normal_normal
import Theorems.hex_93.hex_69.Thm_ReputationExit_commitment_set_nonempty_normal_normal

set_option autoImplicit false



namespace ReputationExit.RNMAux

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory NNReal

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (w : ℝ≥0) (hw : w ≠ 0)
    (mu mu' : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu' : mu' ∈ Set.Ioo (0 : ℝ) 1) (hlt : mu < mu')
    (hfail : ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G' : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu', gaussianPDFReal mu' τ.toNNReal, gaussianPDFReal 0 w⟩
      ∀ c ∈ G'.cstarZero, mu' ≤ 1 / (1 + c))
    (v : ℝ≥0) (hv : v ≠ 0) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    G.cstarZero.Nonempty ∧ ∀ c ∈ G.cstarZero, mu < 1 / (1 + c) := by
  obtain ⟨τ0, hτ0, H0⟩ := hfail
  obtain ⟨τ1, hτ1, H1⟩ :=
    deterrence_iff_affordable_normal_normal cmax hcmax kappa mu' hκ hκ' hmu' w hw
  set τ : ℝ := min τ0 τ1 / 2 with hτ
  have hτpos : 0 < τ := by positivity
  have hτ0' : τ < τ0 := by
    have := min_le_left τ0 τ1; rw [hτ]; linarith
  have hτ1' : τ < τ1 := by
    have := min_le_right τ0 τ1; rw [hτ]; linarith
  have hτv : τ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hτpos).ne'
  -- the stronger regime has no affordable action deterring at its mean
  have hnone : ¬ ∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu' ∧ kappa c1 < 1 := by
    intro hex
    have hall := (H1 τ ⟨hτpos, hτ1'⟩).2 hex
    obtain ⟨c, hc⟩ := (commitment_set_nonempty_normal_normal cmax hcmax kappa mu' hκ hκ' hmu'
      τ.toNNReal w hτv hw).2
    have h1 := hall c hc
    have h2 := H0 τ ⟨hτpos, hτ0'⟩ c hc
    linarith
  have hnodet : ∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c := by
    intro c hc hcμ
    by_contra hk
    push Not at hk
    exact hnone ⟨c, hc, lt_of_le_of_lt hcμ hlt, hk⟩
  exact regime_no_deterrence_normal_normal cmax hcmax kappa mu hκ hκ' hmu v w hv hw hnodet

end ReputationExit.RNMAux


open MeasureTheory Set Filter Topology ProbabilityTheory NNReal ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0) (w : ℝ≥0) (hw : w ≠ 0)
    (mu mu' : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu' : mu' ∈ Set.Ioo (0 : ℝ) 1) (hlt : mu < mu')
    (hfail : ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G' : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu', gaussianPDFReal mu' τ.toNNReal, gaussianPDFReal 0 w⟩
      ∀ c ∈ G'.cstarZero, mu' ≤ 1 / (1 + c))
    (v : ℝ≥0) (hv : v ≠ 0) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    G.cstarZero.Nonempty ∧ ∀ c ∈ G.cstarZero, mu < 1 / (1 + c) :=
  ReputationExit.RNMAux.main cmax hcmax kappa hκ hκ' w hw mu mu' hmu hmu' hlt hfail v hv
