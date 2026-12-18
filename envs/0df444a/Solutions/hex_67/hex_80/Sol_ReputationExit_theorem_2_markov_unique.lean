-- Prove2me | solution 1 for ReputationExit.theorem_2_markov_unique
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:44:12.359095+00:00
-- url     : https://prove2.me/submissions/601f9368-3d4c-4d93-bf8f-1bb2d16e4f52
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bd.hex_81.Thm_ReputationExit_theorem_2_markov_crossing
import Theorems.hex_fe.hex_eb.Thm_ReputationExit_idsds_unique_of_crossing
import Theorems.hex_08.hex_e9.Thm_ReputationExit_nash_survival_eq_cutoff
import Theorems.hex_e0.hex_91.Thm_ReputationExit_signal_dominance_small_noise
import Theorems.hex_70.hex_3a.Thm_ReputationExit_regime_nash_nonempty

set_option autoImplicit false

open ReputationExit Filter MeasureTheory Set Topology

theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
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
    ReputationExit.theorem_2_markov_crossing cmax hcmax kappa q mu cstar hκ hcstar P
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
