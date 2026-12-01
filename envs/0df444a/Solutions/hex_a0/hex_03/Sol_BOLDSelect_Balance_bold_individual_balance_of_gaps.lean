-- Prove2me | solution 1 for BOLDSelect.Balance.bold_individual_balance_of_gaps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:10:05.465375+00:00
-- url     : https://prove2.me/submissions/f394c62e-feac-4db6-b40a-486f518a430b

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_10.hex_ad.Thm_BOLDSelect_Balance_sampleMean_mem
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_27.hex_ea.Thm_BOLDSelect_Balance_bold_same_order_of_consistent
import Theorems.hex_28.hex_33.Thm_BOLDSelect_Balance_gammaRate_ge_min
import Theorems.hex_fd.hex_88.Thm_BOLDSelect_Balance_gammaRate_le_mul_count
import Theorems.hex_ac.hex_94.Thm_BOLDSelect_Balance_argmaxSet_eventually_singleton
import Theorems.hex_ce.hex_b1.Thm_BOLDSelect_Balance_gammaRate_window
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance


private lemma ratio_tendsto_one (f g : ℕ → ℝ)
    (h : ∀ η > 0, ∀ᶠ n in atTop, 0 < g n ∧ 0 < f n ∧ f n ≤ (1 + η) * g n ∧
      g n ≤ (1 + η) * f n) :
    Tendsto (fun n => f n / g n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [h (e / 2) (by positivity)] with n ⟨hg, hf, h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  have hup : f n / g n ≤ 1 + e / 2 := (div_le_iff₀ hg).2 h1
  have hlow : 1 / (1 + e / 2) ≤ f n / g n := by
    rw [div_le_div_iff₀ (by positivity) hg]; nlinarith
  have : 1 - e / 2 ≤ 1 / (1 + e / 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  constructor <;> linarith

private lemma ratio_upper (Gy Gz : ℕ → ℝ) (sel : ℕ → Prop) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ᶠ n : ℕ in atTop, c * n ≤ Gz n)
    (hwy : ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t → t ≤ n →
      Gy n ≤ Gy t + ε' * n)
    (hwz : ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t → t ≤ n →
      Gz t ≤ Gz n + ε' * n)
    (hsel : ∀ᶠ t in atTop, sel t → Gy t ≤ Gz t)
    (hgap : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ sel t) :
    ∀ η > 0, ∀ᶠ n in atTop, Gy n ≤ (1 + η) * Gz n := by
  intro η hη
  obtain ⟨εy, hεy, hy⟩ := hwy (c * η / 2) (by positivity)
  obtain ⟨εz, hεz, hz⟩ := hwz (c * η / 2) (by positivity)
  set ε := min (min εy εz) (1 / 2 : ℝ)
  have hε : 0 < ε := lt_min (lt_min hεy hεz) (by norm_num)
  have hε1 : ε ≤ εy := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ εz := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 1 / 2 := min_le_right _ _
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 hsel
  filter_upwards [hy, hz, hgap ε hε, hlow, eventually_ge_atTop (2 * n1)] with n h1 h2 h3 h4 h5
  obtain ⟨t, ht1, ht2, ht3⟩ := h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hty : (1 - εy) * (n : ℝ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hn) ht1
  have htz : (1 - εz) * (n : ℝ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hn) ht1
  have htn1 : n1 ≤ t := by
    have e1 : (1 - ε) * (n : ℝ) ≥ n / 2 := by nlinarith
    have e2 : ((2 * n1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h5
    push_cast at e2
    have : (n1 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have a1 := h1 t hty ht2
  have a2 := h2 t htz ht2
  have a3 := hn1 t htn1 ht3
  have a4 := mul_le_mul_of_nonneg_left h4 hη.le
  nlinarith

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop)
    (hgap : ∀ z : Fin M, z ≠ xstar → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t = z) :
    ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      Tendsto (fun n => gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar y /
        gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z) atTop (𝓝 1) := by
  intro y z hy hz
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hNdef
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 w xs n with hθdef
  have hθΘ : ∀ n x, θ n x ∈ Θ x := fun n x =>
    sampleMean_mem θ0 w xs x (Θ x) (hΘ.1 x).2.1 (hθ0 x) (hwΘ x) n
  have hμH : ∀ x, μ x ∈ Ioo (a x) (b x) := fun x => (hH x).2
  have hlim : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)) := fun x =>
    sampleMean_tendsto θ0 w xs x (μ x) (hLLN x) (hcons x)
  have hord := bold_same_order_of_consistent hM Fam hFam μ hμ a b hH Θ hΘ hA1 hA2 hA3 w hwΘ hLLN
    θ0 hθ0 xs hxs hcons
  set G : Fin M → ℕ → ℝ≥0∞ := fun v n => gammaRate Fam (N n) (θ n) xstar v with hGdef
  -- `Γ` is eventually finite
  have hfin : ∀ v, ∀ᶠ n in atTop, G v n ≠ ⊤ := by
    intro v
    obtain ⟨C, hC0, hup⟩ := gammaRate_le_mul_count Fam hFam μ Θ a b hΘ hA2 N θ xstar v
      (hμH xstar) (hμH v) hθΘ (hlim xstar) (hlim v)
    filter_upwards [hup] with n hn
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top) hn
  -- sample sizes are of the same order, in real form
  have hK : ∀ x x', ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, (N n x : ℝ) ≤ K * N n x' := by
    intro x x'
    obtain ⟨B, hB1, hB2⟩ := exists_between (hord x x')
    refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB1, (hcons x').eventually_gt_atTop 0] with n hn hp
    have h0 : (N n x' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 := (ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)).1 hn.le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB2.ne (ENNReal.natCast_ne_top _)) h1
    simpa [ENNReal.toReal_mul] using h2
  choose K hK0 hKe using hK
  have hcount : ∀ v, ∃ S : ℝ, 0 < S ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ S * N n v := by
    intro v
    refine ⟨(∑ x, K x v) + 1, by
      have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) => hK0 x v); positivity, ?_⟩
    filter_upwards [eventually_all.2 fun x => hKe x v] with n hn
    have hs := congrArg (Nat.cast : ℕ → ℝ) (sampleCount_sum xs n)
    push_cast at hs
    have h1 : (n : ℝ) ≤ ∑ x, K x v * N n v := by
      rw [← hs]; exact Finset.sum_le_sum fun x _ => hn x
    rw [← Finset.sum_mul] at h1
    have : (0 : ℝ) ≤ N n v := Nat.cast_nonneg _
    nlinarith
  -- linear lower bound on `Γ`
  have hlow : ∀ v, v ≠ xstar → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n ≤ (G v n).toReal := by
    intro v hv
    obtain ⟨c, hc, hl⟩ := gammaRate_ge_min Fam μ a b hA1 N θ xstar v (hxstar v hv).ne'
      (hμH xstar) (hμH v) (hlim xstar) (hlim v)
    obtain ⟨S1, hS1, h1⟩ := hcount xstar
    obtain ⟨S2, hS2, h2⟩ := hcount v
    refine ⟨c / (S1 + S2), by positivity, ?_⟩
    filter_upwards [hl, h1, h2, hfin v] with n hn e1 e2 hf
    have hm : (n : ℝ) ≤ (S1 + S2) * ((min (N n xstar) (N n v) : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      have a1 : (0 : ℝ) ≤ N n xstar := Nat.cast_nonneg _
      have a2 : (0 : ℝ) ≤ N n v := Nat.cast_nonneg _
      rcases le_total (N n xstar : ℝ) (N n v) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hR : c * ((min (N n xstar) (N n v) : ℕ) : ℝ) ≤ (G v n).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hf, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_natCast]
      exact hn
    calc c / (S1 + S2) * n ≤ c / (S1 + S2) * ((S1 + S2) * ((min (N n xstar) (N n v) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = c * ((min (N n xstar) (N n v) : ℕ) : ℝ) := by field_simp
      _ ≤ _ := hR
  -- the BOLD rule at sampling times of suboptimal alternatives
  have harg := argmaxSet_eventually_singleton θ μ hlim xstar hxstar
  have hsel : ∀ v v', v ≠ xstar → v' ≠ xstar →
      ∀ᶠ t in atTop, xs t = v → (G v t).toReal ≤ (G v' t).toReal := by
    intro v v' hv hv'
    filter_upwards [harg, hfin v'] with t ha hf hxt
    have hnot : ¬ 1 < balanceSum Fam (N t) (θ t) xstar := fun hb =>
      hv (hxt ▸ ((hxs t).2 xstar ha).1 hb)
    have := (((hxs t).2 xstar ha).2 hnot).2 v' hv'
    rw [hxt] at this
    exact ENNReal.toReal_mono hf this
  -- window continuity in real form
  have hwin : ∀ v, ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t →
      t ≤ n → (G v n).toReal ≤ (G v t).toReal + ε' * n ∧
        (G v t).toReal ≤ (G v n).toReal + ε' * n := by
    intro v ε' hε'
    obtain ⟨ε, hε, hw⟩ := gammaRate_window Fam hFam μ Θ a b hΘ hA2 xs θ xstar v (hμH xstar)
      (hμH v) (hlim xstar) (hlim v) ε' hε'
    obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hfin v)
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), ?_⟩
    filter_upwards [hw, eventually_ge_atTop (2 * n1)] with n hn hn2 t ht1 ht2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hm1 := min_le_left ε (1 / 2 : ℝ)
    have hm2 := min_le_right ε (1 / 2 : ℝ)
    have hεle : (1 - ε) * (n : ℝ) ≤ t :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hn0) ht1
    have htn1 : n1 ≤ t := by
      have e1 : (1 - min ε (1 / 2)) * (n : ℝ) ≥ n / 2 := by nlinarith
      have e2 : ((2 * n1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
      push_cast at e2
      have : (n1 : ℝ) ≤ t := by linarith
      exact_mod_cast this
    obtain ⟨e1, e2⟩ := hn t hεle ht2
    have ft := hn1 t htn1
    have fn := hn1 n (by omega)
    have hpos : 0 ≤ ε' * n := by positivity
    constructor
    · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ft, ENNReal.ofReal_ne_top⟩) e1
      rwa [ENNReal.toReal_add ft ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos] at this
    · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fn, ENNReal.ofReal_ne_top⟩) e2
      rwa [ENNReal.toReal_add fn ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos] at this
  obtain ⟨cy, hcy, hly⟩ := hlow y hy
  obtain ⟨cz, hcz, hlz⟩ := hlow z hz
  have hc : 0 < min cy cz := lt_min hcy hcz
  have hly' : ∀ᶠ n : ℕ in atTop, min cy cz * n ≤ (G y n).toReal := hly.mono fun n h =>
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) h
  have hlz' : ∀ᶠ n : ℕ in atTop, min cy cz * n ≤ (G z n).toReal := hlz.mono fun n h =>
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) h
  have hup1 := ratio_upper (fun n => (G y n).toReal) (fun n => (G z n).toReal) (fun t => xs t = y)
    _ hc hlz'
    (fun ε' h => by
      obtain ⟨ε, hε, hw⟩ := hwin y ε' h
      exact ⟨ε, hε, hw.mono fun n h t h1 h2 => (h t h1 h2).1⟩)
    (fun ε' h => by
      obtain ⟨ε, hε, hw⟩ := hwin z ε' h
      exact ⟨ε, hε, hw.mono fun n h t h1 h2 => (h t h1 h2).2⟩)
    (hsel y z hy hz) (hgap y hy)
  have hup2 := ratio_upper (fun n => (G z n).toReal) (fun n => (G y n).toReal) (fun t => xs t = z)
    _ hc hly'
    (fun ε' h => by
      obtain ⟨ε, hε, hw⟩ := hwin z ε' h
      exact ⟨ε, hε, hw.mono fun n h t h1 h2 => (h t h1 h2).1⟩)
    (fun ε' h => by
      obtain ⟨ε, hε, hw⟩ := hwin y ε' h
      exact ⟨ε, hε, hw.mono fun n h t h1 h2 => (h t h1 h2).2⟩)
    (hsel z y hz hy) (hgap z hz)
  have hreal : Tendsto (fun n => (G y n).toReal / (G z n).toReal) atTop (𝓝 1) := by
    apply ratio_tendsto_one
    intro η hη
    filter_upwards [hup1 η hη, hup2 η hη, hly', hlz', eventually_gt_atTop 0] with n h1 h2 h3 h4 h5
    have : (0 : ℝ) < n := by exact_mod_cast h5
    have : 0 < min cy cz * n := by positivity
    exact ⟨by linarith, by linarith, h1, h2⟩
  have heq : ∀ᶠ n in atTop,
      ENNReal.ofReal ((G y n).toReal / (G z n).toReal) = G y n / G z n := by
    filter_upwards [hfin y, hfin z, hlz', eventually_gt_atTop 0] with n hy' hz' hl hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < (G z n).toReal := lt_of_lt_of_le (by positivity) hl
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal hy', ENNReal.ofReal_toReal hz']
  have := (ENNReal.tendsto_ofReal hreal).congr' heq
  rw [ENNReal.ofReal_one] at this
  exact this

