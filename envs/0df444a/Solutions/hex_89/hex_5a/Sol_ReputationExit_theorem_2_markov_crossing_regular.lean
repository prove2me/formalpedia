-- Prove2me | solution 1 for ReputationExit.theorem_2_markov_crossing_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:07:44.168843+00:00
-- url     : https://prove2.me/submissions/8a67beed-c8e3-41ee-aa19-b3a0df81c6b2

import Theorems.hex_f4.hex_88.Thm_ReputationExit_single_crossing_regular_prior

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

lemma cstarZero_nonneg (G : RegimeGame) {c : ℝ} (hc : c ∈ G.cstarZero) : 0 ≤ c := by
  obtain ⟨ςn, cn, -, hcn, hlim⟩ := hc
  refine ge_of_tendsto hlim (Eventually.of_forall (fun k => ?_))
  obtain ⟨x, -, hx⟩ := hcn k
  rw [← hx]
  exact x.2.1

/-- The regularity-free part of Assumption 3(1). -/
def RegPart (G : RegimeGame) : Prop :=
  Continuous G.q ∧ Continuous G.p ∧ (∀ x, 0 < G.q x) ∧ (∀ x, 0 < G.p x) ∧
  BddAbove (Set.range G.q) ∧ BddAbove (Set.range G.p) ∧
  Integrable G.q ∧ ∫ x, G.q x = 1 ∧ Integrable G.p

lemma regPart_of_A3 (G : RegimeGame) {ς : ℝ} (h : G.Assumption3 ς) : RegPart G :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem theorem_2_markov_crossing_regular_main (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ∃ L b : ℝ,
      (∀ s t, |Real.log (P τ s) - Real.log (P τ t)| ≤ L * |s - t|) ∧
      HasStrictDerivAt (fun θ => Real.log (P τ θ)) b (1 / (1 + cstar))) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) := by
  classical
  -- the noise threshold for each variance
  let Gt : ℝ → RegimeGame := fun τ => ⟨cmax, hcmax, kappa, mu, P τ, q⟩
  have hex : ∀ τ, 0 < τ → 0 < cstar → RegPart (Gt τ) →
      ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (Gt τ).Assumption3 ς → ∃ xs : ℝ,
        (∀ y < xs, 0 < (Gt τ).gain ς cstar (RegimeGame.cutoff y).1 y) ∧
        (∀ y, xs < y → (Gt τ).gain ς cstar (RegimeGame.cutoff y).1 y < 0) := by
    intro τ hτ hc hR
    obtain ⟨L, b, hL, hb⟩ := hreg τ hτ
    obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi⟩ := hR
    exact single_crossing_regular_prior (Gt τ) hqc hpc hqpos hppos hqb hpb hqi hq1 hpi hc hL hb
  let ς0 : ℝ → ℝ := fun τ =>
    if h : 0 < τ ∧ 0 < cstar ∧ RegPart (Gt τ) then Classical.choose (hex τ h.1 h.2.1 h.2.2) else 1
  have hς0pos : ∀ τ, 0 < ς0 τ := by
    intro τ
    simp only [ς0]
    split_ifs with h
    · exact (Classical.choose_spec (hex τ h.1 h.2.1 h.2.2)).1
    · exact one_pos
  refine ⟨1, one_pos, fun τ => min τ (ς0 τ), fun τ hτ => lt_min hτ.1 (hς0pos τ), ?_, ?_⟩
  · have h1 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto' 0 0 rfl)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (lt_min hτ (hς0pos τ)).le
    · exact Eventually.of_forall (fun τ => min_le_left _ _)
  · intro τ hτ ς G hA3 _ _ hς hςlt hcz hmu
    have hc : 0 < cstar := lt_of_le_of_ne (cstarZero_nonneg G hcz) (Ne.symm hcstar)
    have hR : RegPart (Gt τ) := regPart_of_A3 G hA3
    have hh : 0 < τ ∧ 0 < cstar ∧ RegPart (Gt τ) := ⟨hτ.1, hc, hR⟩
    have hlt : ς < ς0 τ := lt_of_lt_of_le hςlt (min_le_right _ _)
    simp only [ς0, dif_pos hh] at hlt
    exact (Classical.choose_spec (hex τ hh.1 hh.2.1 hh.2.2)).2 ς ⟨hς, hlt⟩ hA3

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0, ∃ L b : ℝ,
      (∀ s t, |Real.log (P τ s) - Real.log (P τ t)| ≤ L * |s - t|) ∧
      HasStrictDerivAt (fun θ => Real.log (P τ θ)) b (1 / (1 + cstar))) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) :=
  ReputationExit.theorem_2_markov_crossing_regular_main cmax hcmax kappa q mu cstar hκ hcstar P hreg
