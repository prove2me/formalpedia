-- Prove2me | solution 1 for FairReplay.theorem_10_4
-- status  : ACCEPTED   (prove)
-- author  : @Mr Robbins
-- created : 2026-11-29T08:43:42.059706+00:00
-- url     : https://prove2.me/submissions/d3884f0a-8692-43d4-b4a8-0f5b1d3497a1

import Mathlib
import Definitions.hex_b8.hex_5c.Def_BanditTrajectory
import Definitions.hex_b8.hex_8b.Def_bernoulliRelativeEntropy
import Definitions.hex_f1.hex_2c.Def_FairReplay_fourWayModel
import Definitions.hex_5d.hex_d8.Def_FairReplay_vertexModel
import Definitions.hex_03.hex_75.Def_FairReplay_IsDeltaCorrect
import Definitions.hex_20.hex_c0.Def_FairReplay_expectedRounds
import Definitions.hex_43.hex_7c.Def_FairReplay_optRounds
import Theorems.hex_39.hex_ac.Thm_FairReplay_theorem_10_4_i_test
import Theorems.hex_38.hex_3b.Thm_FairReplay_theorem_10_4_i_lower
import Theorems.hex_67.hex_b3.Thm_FairReplay_theorem_10_4_ii_test
import Theorems.hex_ca.hex_2b.Thm_FairReplay_theorem_10_4_ii_lower
import Theorems.hex_50.hex_d5.Thm_FairReplay_eq_45
import Theorems.hex_d0.hex_92.Thm_FairReplay_eq_46

open MeasureTheory
namespace FairReplay

/-- Generic transfer: a δ-correct tester with constant finite stopping time `n` yields
`optRounds δ ν₀ ν₁ ≤ ofReal n`. -/
theorem optRounds_le_const {k : ℕ} (δ : ℝ) (ν₀ ν₁ : BanditAlgorithm.StochasticBandit k)
    (π : BanditAlgorithm.BanditPolicy k) (τ : (ℕ → Fin k × ℝ) → ℕ∞)
    (ψ : (ℕ → Fin k × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ)
    (hψ : Measurable[hτ.measurableSpace] ψ) (hcorr : IsDeltaCorrect δ ν₀ ν₁ π τ ψ)
    (n : ℕ) (hn : ∀ ω, τ ω = (n : ℕ∞)) :
    optRounds δ ν₀ ν₁ ≤ ENNReal.ofReal (n : ℝ) := by
  have h1 : optRounds δ ν₀ ν₁ ≤ expectedRounds ν₀ π τ := by
    unfold optRounds
    exact iInf_le_of_le π (iInf_le_of_le τ (iInf_le_of_le ψ (iInf_le_of_le hτ
      (iInf_le_of_le hψ (iInf_le_of_le hcorr (le_refl _))))))
  have h2 : expectedRounds ν₀ π τ = ENNReal.ofReal (n : ℝ) := by
    unfold expectedRounds
    have hpt : (fun ω => (τ ω : ENNReal)) = fun _ => (n : ENNReal) := by
      funext ω; rw [hn ω]; simp
    rw [hpt, lintegral_const, measure_univ, mul_one]
    simp [ENNReal.ofReal_natCast]
  exact h1.trans (le_of_eq h2)

/-- Generic transfer for lower bounds. -/
theorem optRounds_ge_of_lower {k : ℕ} (δ : ℝ) (ν₀ ν₁ : BanditAlgorithm.StochasticBandit k)
    (B : ENNReal)
    (hlow : ∀ (π : BanditAlgorithm.BanditPolicy k) (τ : (ℕ → Fin k × ℝ) → ℕ∞)
      (ψ : (ℕ → Fin k × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
      Measurable[hτ.measurableSpace] ψ → IsDeltaCorrect δ ν₀ ν₁ π τ ψ →
      expectedRounds ν₀ π τ < ⊤ → B ≤ expectedRounds ν₀ π τ) :
    B ≤ optRounds δ ν₀ ν₁ := by
  unfold optRounds
  refine le_iInf ?_
  intro π
  refine le_iInf ?_
  intro τ
  refine le_iInf ?_
  intro ψ
  refine le_iInf ?_
  intro hτ
  refine le_iInf ?_
  intro hψ
  refine le_iInf ?_
  intro hc
  by_cases hfin : expectedRounds ν₀ π τ < ⊤
  · exact hlow π τ ψ hτ hψ hc hfin
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin]
    exact le_top

theorem kl_pos (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    0 < BanditAlgorithm.bernoulliRelativeEntropy (1 - δ) δ := by
  unfold BanditAlgorithm.bernoulliRelativeEntropy
  have h1 : 0 < 1 - δ := by linarith
  have h2 : 0 < δ := hδ
  have hδ1 : δ < 1 := by linarith
  have h3 : 1 - δ ≠ 0 := by linarith
  have h4 : δ ≠ 0 := ne_of_gt h2
  have hlog : Real.log (δ / (1 - δ)) = - Real.log ((1 - δ) / δ) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  simp only [sub_sub_cancel]
  rw [hlog]
  have hkey : (1 - δ) * Real.log ((1 - δ) / δ) + δ * (- Real.log ((1 - δ) / δ)) =
      (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by ring
  rw [hkey]
  apply mul_pos
  · linarith
  · apply Real.log_pos
    rw [one_lt_div h2]
    linarith

theorem log_inv_delta_pos (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    0 < Real.log (1 / δ) := by
  apply Real.log_pos
  rw [one_lt_div hδ]
  linarith

/-- Ceiling absorption: for `0 ≤ q`, `q ≤ A`, `1 ≤ A`, the real cast of `⌈q⌉₊` is at most `2 * A`. -/
theorem ceil_cast_le_two_mul (q A : ℝ) (hq : 0 ≤ q) (hqA : q ≤ A) (hA : 1 ≤ A) :
    ((⌈q⌉₊ : ℕ) : ℝ) ≤ 2 * A := by
  have h1 : ((⌈q⌉₊ : ℕ) : ℝ) < q + 1 := Nat.ceil_lt_add_one hq
  have h2 : q + 1 ≤ A + 1 := by linarith
  have h3 : A + 1 ≤ 2 * A := by linarith
  linarith

/-- Small-`d` strip for the edge KL `K(d) = r log(r/(r-d))` and vertex KL
`V(d) = s log(s/(s+d)) + K(d)`, `r = 1 - p - s`, `b = (1/s + 1/r)/2`. -/
theorem strip_lemma (p s : ℝ) (hp : 0 < p) (hs : 0 < s) (hps : p + s < 1) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 - p - s ∧ R ≤ 1 ∧
      ∀ d : ℝ, 0 < d → d < R →
        0 < (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) ∧
        (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) ≤ 2 * d ∧
        0 < s * Real.log (s / (s + d)) +
            (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) ∧
        s * Real.log (s / (s + d)) +
            (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) ≤
          2 * ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 := by
  have hr : 0 < 1 - p - s := by linarith
  obtain ⟨C45, d45, hC45, hd45, h45⟩ := eq_45 p s hp hs hps
  obtain ⟨C46, d46, hC46, hd46, h46⟩ := eq_46 p s hp hs hps
  have hb : 0 < (1 / s + 1 / (1 - p - s)) / 2 := by
    apply div_pos _ (by norm_num)
    have h1s : 0 < 1 / s := by positivity
    have h1r : 0 < 1 / (1 - p - s) := by positivity
    linarith
  have hCb : 0 < (1 / s + 1 / (1 - p - s)) / 2 / (2 * C46) := by positivity
  have hinv : 0 < 1 / C45 := by positivity
  set R : ℝ := min (min (min (1 - p - s) 1) (min d45 d46)) (min (1 / C45) ((1 / s + 1 / (1 - p - s)) / 2 / (2 * C46))) with hR
  have hRpos : 0 < R := by
    rw [hR]
    exact lt_min (lt_min (lt_min hr one_pos) (lt_min hd45 hd46)) (lt_min hinv hCb)
  have hRr : R ≤ 1 - p - s := by rw [hR]; exact min_le_of_left_le (min_le_of_left_le (min_le_left _ _))
  have hR1 : R ≤ 1 := by rw [hR]; exact min_le_of_left_le (min_le_of_left_le (min_le_right _ _))
  refine ⟨R, hRpos, hRr, hR1, ?_⟩
  intro d hd hdR
  have hdr : d < 1 - p - s := lt_of_lt_of_le hdR hRr
  have hR45 : R ≤ d45 := by
    rw [hR]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hR46 : R ≤ d46 := by
    rw [hR]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hRC : R ≤ 1 / C45 := by
    rw [hR]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hRb : R ≤ (1 / s + 1 / (1 - p - s)) / 2 / (2 * C46) := by
    rw [hR]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hdd45 : d < d45 := lt_of_lt_of_le hdR hR45
  have hdd46 : d < d46 := lt_of_lt_of_le hdR hR46
  have hddC : d < 1 / C45 := lt_of_lt_of_le hdR hRC
  have hcancel : C46 * ((1 / s + 1 / (1 - p - s)) / 2 / (2 * C46)) =
      (1 / s + 1 / (1 - p - s)) / 2 / 2 := by
    field_simp
  have hddb : C46 * d < (1 / s + 1 / (1 - p - s)) / 2 / 2 := by
    have hdlt : d < (1 / s + 1 / (1 - p - s)) / 2 / (2 * C46) := lt_of_lt_of_le hdR hRb
    have h := mul_lt_mul_of_pos_left hdlt hC46
    rw [hcancel] at h
    exact h
  have hr' : 0 < 1 - p - s - d := by linarith
  have hKpos : 0 < Real.log ((1 - p - s) / ((1 - p - s) - d)) := by
    apply Real.log_pos
    rw [one_lt_div hr']
    linarith
  have hK1 : (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) - d ≤ C45 * d ^ 2 :=
    (abs_le.mp (h45 d hd hdd45)).2
  have hcancel45 : C45 * (1 / C45) = 1 := by
    rw [mul_one_div, div_self hC45.ne']
  have hCd1 : C45 * d < 1 := by
    have h := mul_lt_mul_of_pos_left hddC hC45
    rw [hcancel45] at h
    exact h
  have hCd2 : C45 * d ^ 2 ≤ d := by
    calc C45 * d ^ 2 = (C45 * d) * d := by ring
      _ ≤ 1 * d := by exact mul_le_mul_of_nonneg_right (le_of_lt hCd1) (le_of_lt hd)
      _ = d := one_mul d
  have hK2 : (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) ≤ 2 * d := by
    linarith
  have hVabs := h46 d hd hdd46
  have hrew : s * Real.log (s / (s + d)) +
      (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) -
        d ^ 2 / 2 * (1 / s + 1 / (1 - p - s)) =
      (s * Real.log (s / (s + d)) +
        (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d))) -
        ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 := by ring
  rw [hrew] at hVabs
  have hCbd : C46 * d < (1 / s + 1 / (1 - p - s)) / 2 / 2 := hddb
  have hCbd3 : C46 * d ^ 3 ≤ ((1 / s + 1 / (1 - p - s)) / 2 / 2) * d ^ 2 := by
    calc C46 * d ^ 3 = (C46 * d) * d ^ 2 := by ring
      _ ≤ ((1 / s + 1 / (1 - p - s)) / 2 / 2) * d ^ 2 := by
          exact mul_le_mul_of_nonneg_right (le_of_lt hCbd) (sq_nonneg d)
  have hVlo : ((1 / s + 1 / (1 - p - s)) / 2 / 2) * d ^ 2 ≤
      s * Real.log (s / (s + d)) +
        (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) := by
    have h1 := (abs_le.mp hVabs).1
    have hbpos : 0 < (1 / s + 1 / (1 - p - s)) / 2 / 2 := by positivity
    have hsq : 0 < d ^ 2 := by positivity
    have hpos : 0 < ((1 / s + 1 / (1 - p - s)) / 2 / 2) * d ^ 2 :=
      mul_pos hbpos hsq
    linarith
  have hVhi : s * Real.log (s / (s + d)) +
      (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) ≤
        2 * ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 := by
    have h1 := (abs_le.mp hVabs).2
    have h2 : C46 * d ^ 3 ≤ ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 := by
      have h3 : C46 * d ^ 3 ≤ ((1 / s + 1 / (1 - p - s)) / 2 / 2) * d ^ 2 := hCbd3
      have h4 : ((1 / s + 1 / (1 - p - s)) / 2 / 2) * d ^ 2 ≤ ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
        have hb' : 0 ≤ (1 / s + 1 / (1 - p - s)) / 2 := le_of_lt hb
        linarith
      linarith
    calc s * Real.log (s / (s + d)) +
        (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d))
        = ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 +
          (s * Real.log (s / (s + d)) +
            (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) -
            ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2) := by ring
      _ ≤ ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 + C46 * d ^ 3 := by
          have h1' : s * Real.log (s / (s + d)) +
              (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) -
              ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 ≤ C46 * d ^ 3 := h1
          linarith
      _ ≤ ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 +
          ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 := by linarith
      _ = 2 * ((1 / s + 1 / (1 - p - s)) / 2) * d ^ 2 := by ring
  have hVpos : 0 < s * Real.log (s / (s + d)) +
      (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)) := by
    have hd2 : 0 < d ^ 2 := by positivity
    have hbhalf : 0 < (1 / s + 1 / (1 - p - s)) / 2 / 2 := by positivity
    have hstrict : 0 < ((1 / s + 1 / (1 - p - s)) / 2 / 2) * d ^ 2 := mul_pos hbhalf hd2
    linarith
  refine ⟨?_, hK2, hVpos, hVhi⟩
  exact mul_pos hr hKpos

end FairReplay

namespace FairReplay

/-- Intermediate theorem: (33)–(36) assembled directly from the verified components. -/
theorem theorem_10_4_i_lower' (p s d δ : ℝ) (hp : 0 < p) (hs : 0 < s) (hd : 0 < d)
    (hpsd : p + s + d < 1) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (π : BanditAlgorithm.BanditPolicy 1) (τ : (ℕ → Fin 1 × ℝ) → ℕ∞)
    (ψ : (ℕ → Fin 1 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ)
    (hψ : Measurable[hτ.measurableSpace] ψ)
    (hcorr : IsDeltaCorrect δ (fourWayModel p s d false) (fourWayModel p s d true) π τ ψ)
    (hfin : expectedRounds (fourWayModel p s d false) π τ < ⊤) :
    ENNReal.ofReal (BanditAlgorithm.bernoulliRelativeEntropy (1 - δ) δ /
        ((1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)))) ≤
      expectedRounds (fourWayModel p s d false) π τ :=
  theorem_10_4_i_lower p s d δ hp hs hd hpsd hδ hδ2 π τ ψ hτ hψ hcorr hfin

theorem thm10_4_parts (p s d δ : ℝ) (hp : 0 < p) (hs : 0 < s) (hd : 0 < d)
    (hpsd : p + s + d < 1) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    (∃ (π : BanditAlgorithm.BanditPolicy 1) (τ : (ℕ → Fin 1 × ℝ) → ℕ∞)
        (ψ : (ℕ → Fin 1 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
        Measurable[hτ.measurableSpace] ψ ∧
        (∀ ω, τ ω = ((⌈Real.log δ / Real.log (1 - d)⌉₊ : ℕ) : ℕ∞)) ∧
        BanditAlgorithm.banditTrajMeasure (fourWayModel p s d false) π
            {ω | τ ω < ⊤ ∧ ψ ω = true} = 0 ∧
        BanditAlgorithm.banditTrajMeasure (fourWayModel p s d true) π
            {ω | ¬ (τ ω < ⊤ ∧ ψ ω = true)} ≤ ENNReal.ofReal δ) ∧
    (∀ (π : BanditAlgorithm.BanditPolicy 1) (τ : (ℕ → Fin 1 × ℝ) → ℕ∞)
        (ψ : (ℕ → Fin 1 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
        Measurable[hτ.measurableSpace] ψ →
        IsDeltaCorrect δ (fourWayModel p s d false) (fourWayModel p s d true) π τ ψ →
        expectedRounds (fourWayModel p s d false) π τ < ⊤ →
        ENNReal.ofReal (BanditAlgorithm.bernoulliRelativeEntropy (1 - δ) δ /
            ((1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)))) ≤
          expectedRounds (fourWayModel p s d false) π τ) ∧
    (∃ (π : BanditAlgorithm.BanditPolicy 2) (τ : (ℕ → Fin 2 × ℝ) → ℕ∞)
        (ψ : (ℕ → Fin 2 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
        Measurable[hτ.measurableSpace] ψ ∧
        (∀ ω, τ ω = ((⌈2 * Real.log (1 / δ) / d ^ 2⌉₊ : ℕ) : ℕ∞)) ∧
        IsDeltaCorrect δ (vertexModel p s d false) (vertexModel p s d true) π τ ψ) ∧
    (∀ (π : BanditAlgorithm.BanditPolicy 2) (τ : (ℕ → Fin 2 × ℝ) → ℕ∞)
        (ψ : (ℕ → Fin 2 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
        Measurable[hτ.measurableSpace] ψ →
        IsDeltaCorrect δ (vertexModel p s d false) (vertexModel p s d true) π τ ψ →
        expectedRounds (vertexModel p s d false) π τ < ⊤ →
        ENNReal.ofReal (BanditAlgorithm.bernoulliRelativeEntropy (1 - δ) δ /
            (s * Real.log (s / (s + d)) +
              (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)))) ≤
          expectedRounds (vertexModel p s d false) π τ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨π, τ, ψ, hτ, hψ, hceil, h0, h1⟩ :=
      theorem_10_4_i_test p s d δ hp hs hd hpsd hδ hδ2
    exact ⟨π, τ, ψ, hτ, hψ, hceil, h0, h1⟩
  · intro π τ ψ hτ hψ hcorr hfin
    exact theorem_10_4_i_lower p s d δ hp hs hd hpsd hδ hδ2 π τ ψ hτ hψ hcorr hfin
  · obtain ⟨π, τ, ψ, hτ, hψ, hceil, hcorr⟩ :=
      theorem_10_4_ii_test p s d δ hp hs hd hpsd hδ hδ2
    exact ⟨π, τ, ψ, hτ, hψ, hceil, hcorr⟩
  · intro π τ ψ hτ hψ hcorr hfin
    exact theorem_10_4_ii_lower p s d δ hp hs hd hpsd hδ hδ2 π τ ψ hτ hψ hcorr hfin

end FairReplay


namespace FairReplay

/-- Intermediate lemma: the two-sided `Θ` bounds for `Qedge` and `Qvertex`. -/
theorem theorem_10_4_rates (p s δ : ℝ) (hp : 0 < p) (hs : 0 < s) (hps : p + s < 1)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧ d₀ ≤ 1 - p - s ∧
      ∀ d : ℝ, 0 < d → d < d₀ →
        ENNReal.ofReal (c * Real.log (1 / δ) / d) ≤ Qedge p s d δ ∧
        Qedge p s d δ ≤ ENNReal.ofReal (C * Real.log (1 / δ) / d) ∧
        ENNReal.ofReal (c * Real.log (1 / δ) / d ^ 2) ≤ Qvertex p s d δ ∧
        Qvertex p s d δ ≤ ENNReal.ofReal (C * Real.log (1 / δ) / d ^ 2) := by
  set a := BanditAlgorithm.bernoulliRelativeEntropy (1 - δ) δ with ha_def
  set L := Real.log (1 / δ) with hL_def
  set r := 1 - p - s with hr_def
  set b := (1 / s + 1 / r) / 2 with hb_def
  have ha : 0 < a := kl_pos δ hδ hδ2
  have hL : 0 < L := log_inv_delta_pos δ hδ hδ2
  have hr : 0 < r := by rw [hr_def]; linarith
  have hb : 0 < b := by
    rw [hb_def]
    apply div_pos _ (by norm_num)
    have h1s : 0 < 1 / s := by positivity
    have h1r : 0 < 1 / r := by positivity
    linarith
  obtain ⟨R, hRpos, hRr, hR1, hstrip⟩ := strip_lemma p s hp hs hps
  have hRr' : R ≤ r := by rw [hr_def]; exact hRr
  refine ⟨min (a / (2 * L)) (a / (2 * b * L)), 4, min R L, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (by positivity) (by positivity)
  · norm_num
  · exact lt_min hRpos hL
  · calc min R L ≤ R := min_le_left _ _
      _ ≤ r := hRr'
  · intro d hd hdd
    have hdR : d < R := lt_of_lt_of_le hdd (min_le_left _ _)
    have hdL : d < L := lt_of_lt_of_le hdd (min_le_right _ _)
    have hdr : d < r := lt_of_lt_of_le hdR hRr'
    have hd1 : d < 1 := lt_of_lt_of_le hdR hR1
    have hpsd : p + s + d < 1 := by rw [hr_def] at hdr; linarith
    obtain ⟨hKpos, hK2, hVpos, hV2⟩ := hstrip d hd hdR
    set K := r * Real.log (r / (r - d)) with hK_def
    set V := s * Real.log (s / (s + d)) + r * Real.log (r / (r - d)) with hV_def
    have hK : 0 < K := by rw [hK_def]; exact hKpos
    have hV : 0 < V := by rw [hV_def]; exact hVpos
    have hKL : 0 ≤ L := le_of_lt hL
    have hLow1 : ENNReal.ofReal (a / K) ≤ Qedge p s d δ := by
      apply optRounds_ge_of_lower
      intro π τ ψ hτ hψ hcorr hfin
      simpa only [ha_def, hK_def, hr_def] using
        theorem_10_4_i_lower p s d δ hp hs hd hpsd hδ hδ2 π τ ψ hτ hψ hcorr hfin
    have hLow2 : ENNReal.ofReal (a / V) ≤ Qvertex p s d δ := by
      apply optRounds_ge_of_lower
      intro π τ ψ hτ hψ hcorr hfin
      simpa only [ha_def, hV_def, hr_def] using
        theorem_10_4_ii_lower p s d δ hp hs hd hpsd hδ hδ2 π τ ψ hτ hψ hcorr hfin
    have hc1 : min (a / (2 * L)) (a / (2 * b * L)) * L ≤ a / 2 := by
      calc min (a / (2 * L)) (a / (2 * b * L)) * L ≤ (a / (2 * L)) * L := by
            apply mul_le_mul_of_nonneg_right (min_le_left _ _) hKL
        _ = a / 2 := by field_simp
    have hc2 : min (a / (2 * L)) (a / (2 * b * L)) * L ≤ a / (2 * b) := by
      calc min (a / (2 * L)) (a / (2 * b * L)) * L ≤ (a / (2 * b * L)) * L := by
            apply mul_le_mul_of_nonneg_right (min_le_right _ _) hKL
        _ = a / (2 * b) := by field_simp
    have hcle : 0 ≤ min (a / (2 * L)) (a / (2 * b * L)) := le_of_lt (lt_min (by positivity) (by positivity))
    have hV2b : V ≤ 2 * b * d ^ 2 := by
      have h := hV2
      rw [hb_def, hr_def]
      linarith
    have hedgelo : min (a / (2 * L)) (a / (2 * b * L)) * L / d ≤ a / K := by
      rw [div_le_div_iff₀ hd hK]
      have hm1 : min (a / (2 * L)) (a / (2 * b * L)) * L * K ≤
          min (a / (2 * L)) (a / (2 * b * L)) * L * (2 * d) := by
        exact mul_le_mul_of_nonneg_left hK2 (by positivity)
      have hm2 : min (a / (2 * L)) (a / (2 * b * L)) * L * (2 * d) ≤ (a / 2) * (2 * d) := by
        exact mul_le_mul_of_nonneg_right hc1 (by positivity)
      linarith
    have hvertlo : min (a / (2 * L)) (a / (2 * b * L)) * L / d ^ 2 ≤ a / V := by
      rw [div_le_div_iff₀ (by positivity : 0 < d ^ 2) hV]
      have hm1 : min (a / (2 * L)) (a / (2 * b * L)) * L * V ≤
          min (a / (2 * L)) (a / (2 * b * L)) * L * (2 * b * d ^ 2) := by
        exact mul_le_mul_of_nonneg_left hV2b (by positivity)
      have hm2 : min (a / (2 * L)) (a / (2 * b * L)) * L * (2 * b * d ^ 2) ≤
          (a / (2 * b)) * (2 * b * d ^ 2) := by
        exact mul_le_mul_of_nonneg_right hc2 (by positivity)
      have hcan : (a / (2 * b)) * (2 * b * d ^ 2) = a * d ^ 2 := by
        field_simp
      linarith
    have step1 : ENNReal.ofReal (min (a / (2 * L)) (a / (2 * b * L)) * L / d) ≤ ENNReal.ofReal (a / K) :=
      ENNReal.ofReal_le_ofReal hedgelo
    have step2 : ENNReal.ofReal (min (a / (2 * L)) (a / (2 * b * L)) * L / d ^ 2) ≤ ENNReal.ofReal (a / V) :=
      ENNReal.ofReal_le_ofReal hvertlo
    have edgeup : Qedge p s d δ ≤ ENNReal.ofReal (4 * L / d) := by
      obtain ⟨π, τ, ψ, hτ, hψ, hceil, h0, h1⟩ :=
        theorem_10_4_i_test p s d δ hp hs hd hpsd hδ hδ2
      have hcorr : IsDeltaCorrect δ (fourWayModel p s d false) (fourWayModel p s d true) π τ ψ := by
        refine ⟨?_, h1⟩
        rw [h0]
        exact zero_le
      have hn : ∀ ω, τ ω = ((⌈Real.log δ / Real.log (1 - d)⌉₊ : ℕ) : ℕ∞) := hceil
      have hub := optRounds_le_const δ (fourWayModel p s d false) (fourWayModel p s d true)
        π τ ψ hτ hψ hcorr ⌈Real.log δ / Real.log (1 - d)⌉₊ hn
      refine hub.trans (ENNReal.ofReal_le_ofReal ?_)
      have hMpos : 0 < -Real.log (1 - d) := by
        have h1d : 0 < 1 - d := by linarith
        have h1d1 : 1 - d < 1 := by linarith
        have := Real.log_neg h1d h1d1
        linarith
      have hMd : d ≤ -Real.log (1 - d) := by
        have h1d : 0 < 1 - d := by linarith
        have h := Real.log_le_sub_one_of_pos h1d
        linarith
      have hlogd : Real.log δ = -L := by
        rw [hL_def, ← Real.log_inv]
        congr 1
        rw [one_div, inv_inv]
      have hq : Real.log δ / Real.log (1 - d) = L / (-Real.log (1 - d)) := by
        rw [hlogd]
        rw [neg_div, div_neg]
      have hqnn : 0 ≤ Real.log δ / Real.log (1 - d) := by
        rw [hq]
        exact div_nonneg hKL (le_of_lt hMpos)
      have hcast : ((⌈Real.log δ / Real.log (1 - d)⌉₊ : ℕ) : ℝ) <
          Real.log δ / Real.log (1 - d) + 1 :=
        Nat.ceil_lt_add_one hqnn
      have hqle : Real.log δ / Real.log (1 - d) ≤ L / d := by
        rw [hq]
        rw [div_le_div_iff₀ hMpos hd]
        have hML : d * L ≤ (-Real.log (1 - d)) * L := mul_le_mul_of_nonneg_right hMd hKL
        calc L * d = d * L := by ring
          _ ≤ (-Real.log (1 - d)) * L := hML
          _ = L * (-Real.log (1 - d)) := by ring
      have hdLd : 1 ≤ L / d := by
        rw [le_div_iff₀ hd]
        linarith
      have hhor : ((⌈Real.log δ / Real.log (1 - d)⌉₊ : ℕ) : ℝ) ≤ 4 * L / d := by
        have h2A : ((⌈Real.log δ / Real.log (1 - d)⌉₊ : ℕ) : ℝ) ≤ 2 * (L / d) :=
          ceil_cast_le_two_mul _ _ hqnn hqle hdLd
        have h3 : 2 * (L / d) = 4 * L / d - 2 * (L / d) := by ring
        have h4 : 0 ≤ 2 * (L / d) := by
          have h5 : 0 ≤ L / d := div_nonneg hKL (le_of_lt hd)
          linarith
        have h6 : 2 * (L / d) ≤ 4 * L / d := by
          have : 2 * (L / d) = 4 * L / d - 2 * (L / d) := by ring
          linarith
        exact le_trans h2A h6
      exact hhor
    have vertexup : Qvertex p s d δ ≤ ENNReal.ofReal (4 * L / d ^ 2) := by
      obtain ⟨π, τ, ψ, hτ, hψ, hceil, hcorr⟩ :=
        theorem_10_4_ii_test p s d δ hp hs hd hpsd hδ hδ2
      have hub := optRounds_le_const δ (vertexModel p s d false) (vertexModel p s d true)
        π τ ψ hτ hψ hcorr ⌈2 * Real.log (1 / δ) / d ^ 2⌉₊ hceil
      refine hub.trans (ENNReal.ofReal_le_ofReal ?_)
      have hqnn : 0 ≤ 2 * Real.log (1 / δ) / d ^ 2 := by positivity
      have hd2d : d ^ 2 < d := by
        have hpos : 0 < d * (1 - d) := mul_pos hd (by linarith)
        nlinarith
      have hd2L : d ^ 2 < L := lt_trans hd2d hdL
      have hLd2 : 1 ≤ L / d ^ 2 := by
        rw [le_div_iff₀ (by positivity : 0 < d ^ 2)]
        linarith
      have hhor : ((⌈2 * Real.log (1 / δ) / d ^ 2⌉₊ : ℕ) : ℝ) ≤ 4 * L / d ^ 2 := by
        have hqd : 2 * Real.log (1 / δ) / d ^ 2 = 2 * L / d ^ 2 := by rw [hL_def]
        rw [hqd]
        have hid : 2 * L / d ^ 2 = 2 * (L / d ^ 2) := by ring
        have hA1 : 1 ≤ 2 * L / d ^ 2 := by
          rw [hid]
          linarith
        have h2A : ((⌈2 * L / d ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * (2 * L / d ^ 2) :=
          ceil_cast_le_two_mul _ _ (by positivity) le_rfl hA1
        have hfin : 2 * (2 * L / d ^ 2) = 4 * L / d ^ 2 := by ring
        linarith
      exact hhor
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : min (a / (2 * L)) (a / (2 * b * L)) * L / d =
          min (a / (2 * L)) (a / (2 * b * L)) * Real.log (1 / δ) / d := by rw [hL_def]
      rw [heq]
      exact step1.trans hLow1
    · exact edgeup
    · have heq : min (a / (2 * L)) (a / (2 * b * L)) * L / d ^ 2 =
          min (a / (2 * L)) (a / (2 * b * L)) * Real.log (1 / δ) / d ^ 2 := by rw [hL_def]
      rw [heq]
      exact step2.trans hLow2
    · exact vertexup

end FairReplay

namespace FairReplay

/-- Theorem 10.4 assembled: parts (33)–(36) and the rates (37). -/
theorem _root_.solution :
    (∀ p s d δ : ℝ, 0 < p → 0 < s → 0 < d → p + s + d < 1 → 0 < δ → δ < 1 / 2 →
      (∃ (π : BanditAlgorithm.BanditPolicy 1) (τ : (ℕ → Fin 1 × ℝ) → ℕ∞)
          (ψ : (ℕ → Fin 1 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
          Measurable[hτ.measurableSpace] ψ ∧
          (∀ ω, τ ω = ((⌈Real.log δ / Real.log (1 - d)⌉₊ : ℕ) : ℕ∞)) ∧
          BanditAlgorithm.banditTrajMeasure (fourWayModel p s d false) π
              {ω | τ ω < ⊤ ∧ ψ ω = true} = 0 ∧
          BanditAlgorithm.banditTrajMeasure (fourWayModel p s d true) π
              {ω | ¬ (τ ω < ⊤ ∧ ψ ω = true)} ≤ ENNReal.ofReal δ) ∧
      (∀ (π : BanditAlgorithm.BanditPolicy 1) (τ : (ℕ → Fin 1 × ℝ) → ℕ∞)
          (ψ : (ℕ → Fin 1 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
          Measurable[hτ.measurableSpace] ψ →
          IsDeltaCorrect δ (fourWayModel p s d false) (fourWayModel p s d true) π τ ψ →
          expectedRounds (fourWayModel p s d false) π τ < ⊤ →
          ENNReal.ofReal (BanditAlgorithm.bernoulliRelativeEntropy (1 - δ) δ /
              ((1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)))) ≤
            expectedRounds (fourWayModel p s d false) π τ) ∧
      (∃ (π : BanditAlgorithm.BanditPolicy 2) (τ : (ℕ → Fin 2 × ℝ) → ℕ∞)
          (ψ : (ℕ → Fin 2 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
          Measurable[hτ.measurableSpace] ψ ∧
          (∀ ω, τ ω = ((⌈2 * Real.log (1 / δ) / d ^ 2⌉₊ : ℕ) : ℕ∞)) ∧
          IsDeltaCorrect δ (vertexModel p s d false) (vertexModel p s d true) π τ ψ) ∧
      (∀ (π : BanditAlgorithm.BanditPolicy 2) (τ : (ℕ → Fin 2 × ℝ) → ℕ∞)
          (ψ : (ℕ → Fin 2 × ℝ) → Bool) (hτ : BanditAlgorithm.IsBanditStoppingTime τ),
          Measurable[hτ.measurableSpace] ψ →
          IsDeltaCorrect δ (vertexModel p s d false) (vertexModel p s d true) π τ ψ →
          expectedRounds (vertexModel p s d false) π τ < ⊤ →
          ENNReal.ofReal (BanditAlgorithm.bernoulliRelativeEntropy (1 - δ) δ /
              (s * Real.log (s / (s + d)) +
                (1 - p - s) * Real.log ((1 - p - s) / ((1 - p - s) - d)))) ≤
            expectedRounds (vertexModel p s d false) π τ)) ∧
    (∀ p s δ : ℝ, 0 < p → 0 < s → p + s < 1 → 0 < δ → δ < 1 / 2 →
      ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧ d₀ ≤ 1 - p - s ∧
        ∀ d : ℝ, 0 < d → d < d₀ →
          ENNReal.ofReal (c * Real.log (1 / δ) / d) ≤ Qedge p s d δ ∧
          Qedge p s d δ ≤ ENNReal.ofReal (C * Real.log (1 / δ) / d) ∧
          ENNReal.ofReal (c * Real.log (1 / δ) / d ^ 2) ≤ Qvertex p s d δ ∧
          Qvertex p s d δ ≤ ENNReal.ofReal (C * Real.log (1 / δ) / d ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro p s d δ hp hs hd hpsd hδ hδ2
    exact thm10_4_parts p s d δ hp hs hd hpsd hδ hδ2
  · intro p s δ hp hs hps hδ hδ2
    exact theorem_10_4_rates p s δ hp hs hps hδ hδ2

end FairReplay
