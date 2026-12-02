-- Prove2me | solution 1 for BOLDSelect.Balance.bold_normal_optimal_rate_lil
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:05:16.561624+00:00
-- url     : https://prove2.me/submissions/33070b26-f701-4a10-b58b-e53dc1f64421

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_9f.hex_d3.Thm_BOLDSelect_Balance_gammaRate_gaussian
import Theorems.hex_fb.hex_ab.Thm_BOLDSelect_Balance_bold_normal_allocation_rate
import Theorems.hex_bc.hex_fd.Thm_BOLDSelect_Balance_bold_sampleMean_lil_rate_gaussian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma r3_h_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log (Real.log n) / n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => Real.log (Real.log n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      exact div_nonneg (Real.log_nonneg this) (by linarith)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log n by linarith)
      linarith
  have := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at this
  exact this

/-- Local Lipschitz bound for the normal pairwise rate `d²/(2(a/p+b/q))` near `(δ, α₁, α₂)`. -/
lemma r3_lip (a b δ α₁ α₂ : ℝ) (ha : 0 < a) (hb : 0 < b) (h1 : 0 < α₁) (h2 : 0 < α₂) :
    ∃ L ε : ℝ, 0 < ε ∧ ε < α₁ ∧ ε < α₂ ∧ ∀ d p q : ℝ, |d - δ| ≤ ε → |p - α₁| ≤ ε →
      |q - α₂| ≤ ε →
      |d ^ 2 / (2 * (a / p + b / q)) - δ ^ 2 / (2 * (a / α₁ + b / α₂))| ≤
        L * (|d - δ| + |p - α₁| + |q - α₂|) := by
  set F : ℝ × ℝ × ℝ → ℝ := fun z => z.1 ^ 2 / (2 * (a / z.2.1 + b / z.2.2)) with hF
  set c : ℝ × ℝ × ℝ := (δ, α₁, α₂) with hc
  have hden : 2 * (a / α₁ + b / α₂) ≠ 0 := by positivity
  have hcd : ContDiffAt ℝ 1 F c := by
    have hg : ContDiffAt ℝ 1 (fun z : ℝ × ℝ × ℝ => 2 * (a / z.2.1 + b / z.2.2)) c := by
      apply ContDiffAt.mul contDiffAt_const
      apply ContDiffAt.add
      · exact contDiffAt_const.div (contDiffAt_fst.comp _ contDiffAt_snd) h1.ne'
      · exact contDiffAt_const.div (contDiffAt_snd.comp _ contDiffAt_snd) h2.ne'
    have hf : ContDiffAt ℝ 1 (fun z : ℝ × ℝ × ℝ => z.1 ^ 2) c := by fun_prop
    exact hf.div hg hden
  obtain ⟨K, t, ht, hK⟩ := hcd.exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨K, min (r / 2) (min (α₁ / 2) (α₂ / 2)), by positivity, by
    have := min_le_right (r / 2) (min (α₁ / 2) (α₂ / 2))
    have := min_le_left (α₁ / 2) (α₂ / 2); linarith, by
    have := min_le_right (r / 2) (min (α₁ / 2) (α₂ / 2))
    have := min_le_right (α₁ / 2) (α₂ / 2); linarith, ?_⟩
  intro d p q hd hp hq
  have hε : min (r / 2) (min (α₁ / 2) (α₂ / 2)) ≤ r / 2 := min_le_left _ _
  have hdist : dist (d, p, q) c ≤ |d - δ| + |p - α₁| + |q - α₂| := by
    simp only [hc, Prod.dist_eq, Real.dist_eq]
    refine max_le (by linarith [abs_nonneg (p - α₁), abs_nonneg (q - α₂)]) (max_le ?_ ?_) <;>
      linarith [abs_nonneg (p - α₁), abs_nonneg (q - α₂), abs_nonneg (d - δ)]
  have hdist' : dist (d, p, q) c < r := by
    simp only [hc, Prod.dist_eq, Real.dist_eq]
    refine max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hmem : (d, p, q) ∈ t := hrt (Metric.mem_ball.2 hdist')
  have hcmem : c ∈ t := hrt (Metric.mem_ball_self hr)
  have := hK.dist_le_mul _ hmem _ hcmem
  rw [Real.dist_eq] at this
  calc _ = |F (d, p, q) - F c| := rfl
    _ ≤ K * dist (d, p, q) c := this
    _ ≤ K * (|d - δ| + |p - α₁| + |q - α₂|) :=
        mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg K)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) ∧
      ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Fin M, x ≠ xstar →
        |(gammaRate Fam (sampleCount (fun m => X m ω) n)
              (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar x).toReal / n -
          (μ x - μ xstar) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x))| ≤
          C * Real.sqrt (Real.log (Real.log n) / n) := by
  obtain ⟨α, hα, h1, h7, h8, hrate⟩ := bold_normal_allocation_rate hM P Fam s hs hFam μ hμ
    xstar hxstar W hW θ0 X hX
  refine ⟨α, hα, h1, h7, h8, ?_⟩
  have hlil := bold_sampleMean_lil_rate_gaussian hM P Fam s hs hFam μ hμ W hW θ0 X hX
  filter_upwards [hrate, hlil] with ω a1 a2
  obtain ⟨C1, hC1⟩ := a1
  obtain ⟨C2, hC2⟩ := a2
  set h : ℕ → ℝ := fun n => Real.sqrt (Real.log (Real.log n) / n) with hh
  have key : ∀ x : Fin M, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, x ≠ xstar →
      |(gammaRate Fam (sampleCount (fun m => X m ω) n)
            (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar x).toReal / n -
        (μ x - μ xstar) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x))| ≤ C * h n := by
    intro x
    by_cases hx : x = xstar
    · exact ⟨0, Eventually.of_forall fun n hn => absurd hx hn⟩
    have hsx : 0 < (s x : ℝ) := by have := hs x; positivity
    have hss : 0 < (s xstar : ℝ) := by have := hs xstar; positivity
    obtain ⟨L, ε, hε, hε1, hε2, hL⟩ :=
      r3_lip (s xstar) (s x) (μ x - μ xstar) (α xstar) (α x) hss hsx (hα xstar) (hα x)
    set B := 2 * |C2| + 2 * |C1| + 1 with hB
    have hBpos : 0 < B := by positivity
    have hsmall : ∀ᶠ n : ℕ in atTop, h n ≤ ε / B := by
      have := (r3_h_tendsto).eventually (gt_mem_nhds (show (0 : ℝ) < ε / B by positivity))
      filter_upwards [this] with n hn using hn.le
    refine ⟨L * B, ?_⟩
    filter_upwards [hC1, hC2, hsmall, eventually_ge_atTop 1] with n b1 b2 b3 b4 _
    have hn : (0 : ℝ) < n := by exact_mod_cast b4
    have hh0 : 0 ≤ h n := Real.sqrt_nonneg _
    set N := sampleCount (fun m => X m ω) n with hN
    set θ := sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n with hθ
    have e1 : ∀ y, |(N y : ℝ) / n - α y| ≤ |C1| * h n := fun y =>
      (b1 y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh0)
    have e2 : ∀ y, |θ y - μ y| ≤ |C2| * h n := fun y =>
      (b2 y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh0)
    have hBh : B * h n ≤ ε := by
      have := mul_le_mul_of_nonneg_left b3 hBpos.le
      rwa [mul_div_cancel₀ _ hBpos.ne'] at this
    have hC1h : |C1| * h n ≤ ε := by
      have : |C1| * h n ≤ B * h n :=
        mul_le_mul_of_nonneg_right (by simp only [hB]; linarith [abs_nonneg C2]) hh0
      linarith
    have ed : |(θ x - θ xstar) - (μ x - μ xstar)| ≤ 2 * |C2| * h n := by
      have : (θ x - θ xstar) - (μ x - μ xstar) = (θ x - μ x) - (θ xstar - μ xstar) := by ring
      rw [this]
      calc _ ≤ |θ x - μ x| + |θ xstar - μ xstar| := abs_sub _ _
        _ ≤ |C2| * h n + |C2| * h n := add_le_add (e2 x) (e2 xstar)
        _ = 2 * |C2| * h n := by ring
    have hed : 2 * |C2| * h n ≤ ε := by
      have : 2 * |C2| * h n ≤ B * h n :=
        mul_le_mul_of_nonneg_right (by simp only [hB]; linarith [abs_nonneg C1]) hh0
      linarith
    have hp1 := e1 xstar
    have hp2 := e1 x
    have hN1 : 0 < (N xstar : ℝ) := by
      have : α xstar - ε ≤ (N xstar : ℝ) / n := by
        have := (abs_le.1 (hp1.trans hC1h)).1; linarith
      have : 0 < (N xstar : ℝ) / n := by linarith
      exact (div_pos_iff_of_pos_right hn).1 this
    have hN2 : 0 < (N x : ℝ) := by
      have : α x - ε ≤ (N x : ℝ) / n := by
        have := (abs_le.1 (hp2.trans hC1h)).1; linarith
      have : 0 < (N x : ℝ) / n := by linarith
      exact (div_pos_iff_of_pos_right hn).1 this
    have hgr := gammaRate_gaussian Fam s hs hFam N θ xstar x (by exact_mod_cast hN1)
      (by exact_mod_cast hN2)
    have hval : (gammaRate Fam N θ xstar x).toReal / n =
        (θ x - θ xstar) ^ 2 / (2 * ((s xstar : ℝ) / ((N xstar : ℝ) / n) +
          (s x : ℝ) / ((N x : ℝ) / n))) := by
      rw [hgr, ENNReal.toReal_ofReal (by positivity)]
      field_simp
      ring
    rw [hval]
    refine (hL _ _ _ (ed.trans hed) (hp1.trans hC1h) (hp2.trans hC1h)).trans ?_
    have hL0 : 0 ≤ L := by
      by_contra hneg
      push Not at hneg
      have := hL (μ x - μ xstar + ε) (α xstar) (α x) (by simp [abs_of_pos hε]) (by simp [hε.le])
        (by simp [hε.le])
      have h0 : 0 ≤ |(μ x - μ xstar + ε) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) -
          (μ x - μ xstar) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x))| := abs_nonneg _
      have : L * (|μ x - μ xstar + ε - (μ x - μ xstar)| + |α xstar - α xstar| + |α x - α x|) < 0 := by
        apply mul_neg_of_neg_of_pos hneg
        simp [abs_of_pos hε, hε]
      linarith
    calc L * (|(θ x - θ xstar) - (μ x - μ xstar)| + |(N xstar : ℝ) / n - α xstar| +
          |(N x : ℝ) / n - α x|)
        ≤ L * (2 * |C2| * h n + |C1| * h n + |C1| * h n) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add ed hp1) hp2) hL0
      _ ≤ L * B * h n := by
          rw [show L * B * h n = L * (B * h n) by ring]
          apply mul_le_mul_of_nonneg_left _ hL0
          simp only [hB]
          nlinarith [abs_nonneg C1, abs_nonneg C2]
  choose Cf hCf using key
  refine ⟨∑ x, |Cf x|, ?_⟩
  filter_upwards [eventually_all.2 hCf] with n hn x hx
  refine (hn x hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (le_abs_self _).trans (Finset.single_le_sum (fun y _ => abs_nonneg (Cf y))
    (Finset.mem_univ x))


