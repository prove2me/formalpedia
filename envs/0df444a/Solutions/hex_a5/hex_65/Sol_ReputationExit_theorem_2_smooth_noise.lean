-- Prove2me | solution 1 for ReputationExit.theorem_2_smooth_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:33:16.498589+00:00
-- url     : https://prove2.me/submissions/994c63d1-4233-406a-9b9f-1b48760839f3

import Theorems.hex_8c.hex_db.Thm_ReputationExit_theorem_2_markov_crossing_smooth_noise
import Theorems.hex_fe.hex_eb.Thm_ReputationExit_idsds_unique_of_crossing
import Theorems.hex_08.hex_e9.Thm_ReputationExit_nash_survival_eq_cutoff
import Theorems.hex_e0.hex_91.Thm_ReputationExit_signal_dominance_small_noise
import Theorems.hex_70.hex_3a.Thm_ReputationExit_regime_nash_nonempty
import Theorems.hex_d9.hex_5b.Thm_ReputationExit_theorem_2_markov_pooling
import Theorems.hex_8c.hex_50.Thm_ReputationExit_theorem_2_part1_survival
import Theorems.hex_ac.hex_08.Thm_ReputationExit_theorem_2_part2

set_option autoImplicit false

namespace ReputationExit.T2SNAux

open ReputationExit Filter MeasureTheory Set Topology ProbabilityTheory

theorem unique_g (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt q (q' w) w) (A : ℝ)
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        (1 / (1 + cstar) < mu → E.lowerResp 1 cs = E.upperResp 1 cs) := by
  classical
  obtain ⟨τ1, hτ1, ς1, hς1p, hς1t, hW⟩ :=
    ReputationExit.theorem_2_markov_crossing_smooth_noise cmax hcmax kappa q mu cstar hκ hcstar P q' hqd A hqA hq'A
  by_cases hc0 : 0 < cstar
  swap
  · refine ⟨1, one_pos, fun τ => τ, fun τ hτ => hτ.1,
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
    intro τ _ ς G _ _ _ _ _ hcz E cs _
    exfalso; apply hc0
    obtain ⟨ςn, cn, -, hcn, hlim⟩ := hcz
    have h0 : 0 ≤ cstar := by
      refine isClosed_Ici.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      obtain ⟨d, -, hd⟩ := hcn k
      rw [← hd]; exact d.2.1
    exact lt_of_le_of_ne h0 (Ne.symm hcstar)
  let Gt : ℝ → RegimeGame := fun τ => ⟨cmax, hcmax, kappa, mu, P τ, q⟩
  have hex : ∀ τ : ℝ, ∃ ς0 > 0, ((Continuous q ∧ Continuous (P τ) ∧ (∀ x, 0 < q x) ∧
      (∀ x, 0 < P τ x) ∧ BddAbove (Set.range q) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable q ∧ ∫ x, q x = 1 ∧ Integrable (P τ)) →
      ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (Gt τ).Assumption3 ς → ∀ c ∈ Set.Icc cstar cstar,
      (∀ x < -1, c / (1 + c) < (Gt τ).condCdfTheta ς x 0) ∧
      (∀ x, 2 ≤ x → (Gt τ).condCdfTheta ς x 1 < c / (1 + c))) := by
    intro τ
    by_cases h : Continuous q ∧ Continuous (P τ) ∧ (∀ x, 0 < q x) ∧
      (∀ x, 0 < P τ x) ∧ BddAbove (Set.range q) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable q ∧ ∫ x, q x = 1 ∧ Integrable (P τ)
    · obtain ⟨ς0, h0, h1⟩ := signal_dominance_small_noise (Gt τ) h.1 h.2.1 h.2.2.1
        h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
        hc0 (le_refl cstar)
      exact ⟨ς0, h0, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose ς0 hς0pos hς0spec using hex
  refine ⟨τ1, hτ1, fun τ => min (ς1 τ) (ς0 τ), fun τ hτ => lt_min (hς1p τ hτ) (hς0pos τ), ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hς1t ?_
      (Eventually.of_forall (fun τ => min_le_left _ _))
    filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds hτ1)] with τ hτ
    exact le_min (hς1p τ ⟨hτ.1, hτ.2⟩).le (hς0pos τ).le
  intro τ hτ ς G hA3 hvar hV hς0 hςb hcz E cs hlt
  have hReg := (⟨hA3.1, hA3.2.1, hA3.2.2.1, hA3.2.2.2.1, hA3.2.2.2.2.1, hA3.2.2.2.2.2.1,
    hA3.2.2.2.2.2.2.1, hA3.2.2.2.2.2.2.2.1, hA3.2.2.2.2.2.2.2.2.1⟩ : Continuous q ∧
      Continuous (P τ) ∧ (∀ x, 0 < q x) ∧
      (∀ x, 0 < P τ x) ∧ BddAbove (Set.range q) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable q ∧ ∫ x, q x = 1 ∧ Integrable (P τ))
  obtain ⟨xs, hpos, hneg⟩ := hW τ hτ ς hA3 hvar hV hς0
    (lt_of_lt_of_le hςb (min_le_left _ _)) hcz hlt
  obtain ⟨hdomL, hdomU⟩ := hς0spec τ hReg ς ⟨hς0, lt_of_lt_of_le hςb (min_le_right _ _)⟩ hA3
    cstar ⟨le_rfl, le_rfl⟩
  have huniq := (idsds_unique_of_crossing G hς0 hA3 hc0 xs (-1) 2 hdomL hdomU hpos hneg).2.2
  have hval : ∀ r ∈ E.resp (PMF.pure cs),
      E.repeatedValue 1 r cs = E.repeatedValue 1 (RegimeGame.cutoff xs) cs := by
    intro r hr
    have := (nash_survival_eq_cutoff G hς0 hA3 cs xs huniq r hr).2
    show G.survivalProb ς r.1 * (1 - kappa cstar) / (1 - 1 * G.survivalProb ς r.1) =
      G.survivalProb ς (RegimeGame.cutoff xs).1 * (1 - kappa cstar) /
        (1 - 1 * G.survivalProb ς (RegimeGame.cutoff xs).1)
    rw [this]
  have hCsub : ({0, cstar} : Set ℝ) ⊆ Icc 0 cstar := by
    intro c hc
    rcases hc with h | hc
    · rw [h]; exact ⟨le_rfl, hc0.le⟩
    · rw [mem_singleton_iff] at hc; rw [hc]; exact ⟨hc0.le, le_rfl⟩
  obtain ⟨r0, hr0⟩ := regime_nash_nonempty G hς0 hA3 hCsub (PMF.pure cs)
  have himg : (fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs) =
      {E.repeatedValue 1 (RegimeGame.cutoff xs) cs} := by
    ext v
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hval r hr
    · intro hv; rw [mem_singleton_iff] at hv; rw [hv]; exact ⟨r0, hr0, hval r0 hr0⟩
  unfold Env.lowerResp Env.upperResp
  rw [himg, csInf_singleton, csSup_singleton]


theorem part1_g (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt q (q' w) w) (A : ℝ)
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) :
    ∀ η > (0 : ℝ), ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧ E.lowerMarkov cs 1 p0 = E.upperStackelberg 1) := by
  intro η _
  obtain ⟨τ1, hτ1, ς1, hς1p, hς1t, h1⟩ :=
    ReputationExit.theorem_2_markov_pooling cmax hcmax kappa q mu cstar hκ hcstar P
  obtain ⟨τ2, hτ2, ς2, hς2p, hς2t, h2⟩ :=
    unique_g cmax hcmax kappa q mu cstar hκ hcstar P q' hqd A hqA hq'A
  refine ⟨min τ1 τ2, lt_min hτ1 hτ2, fun τ => min (ς1 τ) (ς2 τ), fun τ hτ => ?_, ?_, ?_⟩
  · exact lt_min (hς1p τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩)
      (hς2p τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩)
  · have := hς1t.min hς2t
    simpa using this
  · intro τ hτ ς G hA3 hvar hV hς0 hςb hcz E cs p0 hp0 hlt
    have hτa : τ ∈ Set.Ioo (0 : ℝ) τ1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτb : τ ∈ Set.Ioo (0 : ℝ) τ2 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
    obtain ⟨hne, hset, hst⟩ := h1 τ hτa ς hA3 hvar hV hς0
      (lt_of_lt_of_le hςb (min_le_left _ _)) hcz p0 hp0 hlt
    have hu := h2 τ hτb ς hA3 hvar hV hς0 (lt_of_lt_of_le hςb (min_le_right _ _)) hcz hlt
    refine ⟨hne, ?_⟩
    unfold Env.lowerMarkov
    rw [hset, hst, ← hu]
    rfl


theorem main_g (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt q (q' w) w) (A : ℝ)
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by
  intro η hη
  obtain ⟨τ1, hτ1, ς1, hς1p, hς1t, h1⟩ :=
    part1_g cmax hcmax kappa q mu cstar hκ hcstar P q' hqd A hqA hq'A η hη
  obtain ⟨τ2, hτ2, ς2, hς2p, hς2t, h2⟩ :=
    ReputationExit.theorem_2_part1_survival cmax hcmax kappa q mu cstar hκ hcstar P η hη
  obtain ⟨τ3, hτ3, ς3, hς3p, hς3t, h3⟩ :=
    ReputationExit.theorem_2_part2 cmax hcmax kappa q mu cstar hκ hcstar P η hη
  refine ⟨min τ1 (min τ2 τ3), lt_min hτ1 (lt_min hτ2 hτ3),
    fun τ => min (ς1 τ) (min (ς2 τ) (ς3 τ)), fun τ hτ => ?_, ?_, ?_⟩
  · have hτa : τ ∈ Set.Ioo (0 : ℝ) τ1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτb : τ ∈ Set.Ioo (0 : ℝ) τ2 :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hτc : τ ∈ Set.Ioo (0 : ℝ) τ3 :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
    exact lt_min (hς1p τ hτa) (lt_min (hς2p τ hτb) (hς3p τ hτc))
  · have := hς1t.min (hς2t.min hς3t)
    simpa using this
  · intro τ hτ ς G hA3 hvar hV hς0 hςb hcz E cs p0 hp0
    have hτa : τ ∈ Set.Ioo (0 : ℝ) τ1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτb : τ ∈ Set.Ioo (0 : ℝ) τ2 :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hτc : τ ∈ Set.Ioo (0 : ℝ) τ3 :=
      ⟨hτ.1, lt_of_lt_of_le hτ.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
    have a := h1 τ hτa ς hA3 hvar hV hς0 (lt_of_lt_of_le hςb (min_le_left _ _)) hcz p0 hp0
    have b := h2 τ hτb ς hA3 hvar hV hς0
      (lt_of_lt_of_le hςb ((min_le_right _ _).trans (min_le_left _ _))) hcz p0 hp0
    have c := h3 τ hτc ς hA3 hvar hV hς0
      (lt_of_lt_of_le hςb ((min_le_right _ _).trans (min_le_right _ _))) hcz p0 hp0
    exact ⟨fun hlt => ⟨(a hlt).1, (a hlt).2, (b hlt).1, (b hlt).2⟩, c⟩


end ReputationExit.T2SNAux

open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt q (q' w) w) (A : ℝ)
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) :=
  ReputationExit.T2SNAux.main_g cmax hcmax kappa q mu cstar hκ hcstar P q' hqd A hqA hq'A
