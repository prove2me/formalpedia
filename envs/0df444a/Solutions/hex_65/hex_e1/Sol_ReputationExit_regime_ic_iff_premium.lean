-- Prove2me | solution 1 for ReputationExit.regime_ic_iff_premium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:36.293628+00:00
-- url     : https://prove2.me/submissions/814980a2-194b-42db-896f-1d3d47b7643d

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_fb.hex_32.Thm_ReputationExit_dominance_regions

set_option autoImplicit false



namespace ReputationExit.T8D

open MeasureTheory Set

lemma surv_pos (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (π : AttackProfile) : 0 < G.survivalProb ς π.1 := by
  have hup := (dominance_regions G hς hA3 π).2.1
  obtain ⟨-, -, -, hppos, -, -, -, -, hpi, -⟩ := hA3
  have h1 : 0 < ∫ θ in Ici 1, G.p θ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun θ => (hppos θ).le)) hpi.integrableOn]
    have : Function.support G.p = univ := by
      ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hppos t).ne'
    rw [this, univ_inter, Real.volume_Ici]; exact ENNReal.zero_lt_top
  refine lt_of_lt_of_le h1 ?_
  unfold RegimeGame.survivalProb
  exact setIntegral_mono_set hpi.integrableOn
    (Filter.Eventually.of_forall (fun θ => (hppos θ).le))
    (Filter.Eventually.of_forall (fun θ hθ => hup θ hθ))

end ReputationExit.T8D

namespace ReputationExit

open MeasureTheory Set

/-- **Assumption 1 holds in the regime game** (p. 21: "Note Assumption 1 is satisfied as well as
`1 - κ(c) < 1 - κ(0)` for all `c > 0`"). For every attack profile and every continuation value
`m`, the action `0` is the unique maximizer over `[0, \bar c]` both of `f(π)[v(c) + m]` and of
`v(c) = 1 - κ(c)`; in particular `1 - κ(c) < 1 - κ(0)` for every `c ∈ (0, \bar c]`. -/
theorem regime_assumption1_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hκ : G.CostStanding) (π : AttackProfile) (m : ℝ) :
    {c ∈ Icc 0 G.cmax | ∀ d ∈ Icc 0 G.cmax,
        G.survivalProb ς π.1 * (1 - G.kappa d + m) ≤ G.survivalProb ς π.1 * (1 - G.kappa c + m)}
      = {0} ∧
    {c ∈ Icc 0 G.cmax | ∀ d ∈ Icc 0 G.cmax, 1 - G.kappa d ≤ 1 - G.kappa c} = {0} ∧
    ∀ c ∈ Icc 0 G.cmax, 0 < c → 1 - G.kappa c < 1 - G.kappa 0 := by
  obtain ⟨-, hmono, hk0, -⟩ := hκ
  have hf := T8D.surv_pos G hς hA3 π
  have h0 : (0 : ℝ) ∈ Icc 0 G.cmax := ⟨le_rfl, G.cmax_pos.le⟩
  have hlt : ∀ c ∈ Icc 0 G.cmax, 0 < c → G.kappa 0 < G.kappa c := fun c hc hc0 =>
    hmono h0 hc hc0
  have hge : ∀ d ∈ Icc 0 G.cmax, G.kappa 0 ≤ G.kappa d := by
    intro d hd
    rcases eq_or_lt_of_le hd.1 with h | h
    · rw [← h]
    · exact (hlt d hd h).le
  have key : ∀ c ∈ Icc 0 G.cmax, G.kappa c ≤ G.kappa 0 → c = 0 := by
    intro c hc hle
    by_contra hne
    have := hlt c hc (lt_of_le_of_ne hc.1 (Ne.symm hne))
    linarith
  refine ⟨?_, ?_, fun c hc hc0 => by linarith [hlt c hc hc0]⟩
  · ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hc, hall⟩
      have := hall 0 h0
      have h2 : 1 - G.kappa 0 + m ≤ 1 - G.kappa c + m := le_of_mul_le_mul_left this hf
      exact key c hc (by linarith)
    · rintro rfl
      refine ⟨h0, fun d hd => ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith [hge d hd]) hf.le
  · ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hc, hall⟩
      have := hall 0 h0
      exact key c hc (by linarith)
    · rintro rfl
      exact ⟨h0, fun d hd => by linarith [hge d hd]⟩

end ReputationExit



namespace ReputationExit.RICAux

open MeasureTheory Set

/-- Survival-form algebra (p. 36). -/
lemma survival_form (S0 S1 k : ℝ) (h0 : S0 < 1) (h1 : S1 < 1) :
    (k < S1 * (1 - k) / (1 - S1) - S0 / (1 - S0) ↔ k * (1 - S0) < S1 - S0) := by
  have a0 : 0 < 1 - S0 := by linarith
  have a1 : 0 < 1 - S1 := by linarith
  have e : S1 * (1 - k) / (1 - S1) - S0 / (1 - S0) - k =
      ((S1 - S0) - k * (1 - S0)) / ((1 - S1) * (1 - S0)) := by
    field_simp; ring
  constructor
  · intro h
    have : 0 < ((S1 - S0) - k * (1 - S0)) / ((1 - S1) * (1 - S0)) := by rw [← e]; linarith
    have := (div_pos_iff_of_pos_right (mul_pos a1 a0)).1 this
    linarith
  · intro h
    have : 0 < ((S1 - S0) - k * (1 - S0)) / ((1 - S1) * (1 - S0)) :=
      div_pos (by linarith) (mul_pos a1 a0)
    linarith

theorem main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς) (hκ0 : G.kappa 0 = 0)
    (C : Set ℝ) (h0 : (0 : ℝ) ∈ C) (c : (G.toEnv ς C h0).C) (V : ℝ)
    (hne : ∃ β ∈ Set.Icc (0 : ℝ) 1,
      ((G.toEnv ς C h0).resp ((G.toEnv ς C h0).binary β c)).Nonempty) :
    ((G.toEnv ς C h0).StrictICAt 1 c V ↔ G.kappa c < V - (G.toEnv ς C h0).upperStatic 1) ∧
    ((G.toEnv ς C h0).WeakICAt 1 c V ↔ G.kappa c ≤ V - (G.toEnv ς C h0).upperStatic 1) ∧
    (∀ S0 S1 : ℝ, S0 < 1 → S1 < 1 →
      (G.kappa c < S1 * (1 - G.kappa c) / (1 - S1) - S0 / (1 - S0) ↔
        G.kappa c * (1 - S0) < S1 - S0)) := by
  have hz : (((G.toEnv ς C h0).zero : (G.toEnv ς C h0).C) : ℝ) = 0 := rfl
  -- the per-response inequality, rewritten
  have key : ∀ r : AttackProfile,
      ((G.toEnv ς C h0).pay r (G.toEnv ς C h0).zero + 1 * ((G.toEnv ς C h0).surv r (G.toEnv ς C h0).zero * (G.toEnv ς C h0).upperStatic 1) <
        (G.toEnv ς C h0).pay r c + 1 * ((G.toEnv ς C h0).surv r c * V)) ↔
      G.survivalProb ς r.1 * (G.kappa c - (V - (G.toEnv ς C h0).upperStatic 1)) < 0 := by
    intro r
    show G.survivalProb ς r.1 * (1 - G.kappa (((G.toEnv ς C h0).zero : (G.toEnv ς C h0).C) : ℝ)) +
        1 * (G.survivalProb ς r.1 * (G.toEnv ς C h0).upperStatic 1) <
        G.survivalProb ς r.1 * (1 - G.kappa c) + 1 * (G.survivalProb ς r.1 * V) ↔ _
    rw [hz, hκ0]
    constructor <;> intro h <;> nlinarith
  have keyw : ∀ r : AttackProfile,
      ((G.toEnv ς C h0).pay r (G.toEnv ς C h0).zero + 1 * ((G.toEnv ς C h0).surv r (G.toEnv ς C h0).zero * (G.toEnv ς C h0).upperStatic 1) ≤
        (G.toEnv ς C h0).pay r c + 1 * ((G.toEnv ς C h0).surv r c * V)) ↔
      G.survivalProb ς r.1 * (G.kappa c - (V - (G.toEnv ς C h0).upperStatic 1)) ≤ 0 := by
    intro r
    show G.survivalProb ς r.1 * (1 - G.kappa (((G.toEnv ς C h0).zero : (G.toEnv ς C h0).C) : ℝ)) +
        1 * (G.survivalProb ς r.1 * (G.toEnv ς C h0).upperStatic 1) ≤
        G.survivalProb ς r.1 * (1 - G.kappa c) + 1 * (G.survivalProb ς r.1 * V) ↔ _
    rw [hz, hκ0]
    constructor <;> intro h <;> nlinarith
  have hpos : ∀ r : AttackProfile, 0 < G.survivalProb ς r.1 :=
    fun r => ReputationExit.T8D.surv_pos G hς hA3 r
  obtain ⟨β0, hβ0, r0, hr0⟩ := hne
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    fun S0 S1 h0' h1' => survival_form S0 S1 _ h0' h1'⟩
  · have := (key r0).1 (h β0 hβ0 r0 hr0)
    have hs := hpos r0
    by_contra hc
    push Not at hc
    have : 0 ≤ G.survivalProb ς r0.1 * (G.kappa c - (V - (G.toEnv ς C h0).upperStatic 1)) :=
      mul_nonneg hs.le (by linarith)
    linarith
  · intro β _ r _
    rw [key]
    exact mul_neg_of_pos_of_neg (hpos r) (by linarith)
  · have := (keyw r0).1 (h β0 hβ0 r0 hr0)
    have hs := hpos r0
    by_contra hc
    push Not at hc
    have : 0 < G.survivalProb ς r0.1 * (G.kappa c - (V - (G.toEnv ς C h0).upperStatic 1)) :=
      mul_pos hs (by linarith)
    linarith
  · intro β _ r _
    rw [keyw]
    exact mul_nonpos_of_nonneg_of_nonpos (hpos r).le (by linarith)

end ReputationExit.RICAux


open ReputationExit MeasureTheory Set in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς) (hκ0 : G.kappa 0 = 0)
    (C : Set ℝ) (h0 : (0 : ℝ) ∈ C) (c : (G.toEnv ς C h0).C) (V : ℝ)
    (hne : ∃ β ∈ Set.Icc (0 : ℝ) 1,
      ((G.toEnv ς C h0).resp ((G.toEnv ς C h0).binary β c)).Nonempty) :
    ((G.toEnv ς C h0).StrictICAt 1 c V ↔ G.kappa c < V - (G.toEnv ς C h0).upperStatic 1) ∧
    ((G.toEnv ς C h0).WeakICAt 1 c V ↔ G.kappa c ≤ V - (G.toEnv ς C h0).upperStatic 1) ∧
    (∀ S0 S1 : ℝ, S0 < 1 → S1 < 1 →
      (G.kappa c < S1 * (1 - G.kappa c) / (1 - S1) - S0 / (1 - S0) ↔
        G.kappa c * (1 - S0) < S1 - S0)) :=
  ReputationExit.RICAux.main G hς hA3 hκ0 C h0 c V hne
