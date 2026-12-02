-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:12:53.213632+00:00
-- url     : https://prove2.me/submissions/ca522087-05a0-4f5d-83d6-75bced2962e2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_f4.hex_52.Thm_OfflineStochMatch_Attenuation_side_lc_two_moments

namespace OfflineStochMatch.Attenuation.MomAux

/-- `log (1 - x) ≤ -Σ_{k<d} x^{k+1}/(k+1)` for `0 ≤ x < 1`. -/
lemma log_one_sub_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (d : ℕ) :
    Real.log (1 - x) ≤ -∑ k ∈ Finset.range d, x ^ (k + 1) / (k + 1) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have := sum_le_hasSum (Finset.range d) (fun k _ => by positivity) hs
  linarith

/-- One factor: `1 - x ≤ exp(-Σ_{k<d} x^{k+1}/(k+1))` for `0 ≤ x ≤ 1`. -/
lemma one_sub_le_exp (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (d : ℕ) :
    1 - x ≤ Real.exp (-∑ k ∈ Finset.range d, x ^ (k + 1) / (k + 1)) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp only [sub_self]; exact (Real.exp_pos _).le
  · have hpos : 0 < 1 - x := by linarith
    calc 1 - x = Real.exp (Real.log (1 - x)) := (Real.exp_log hpos).symm
      _ ≤ _ := Real.exp_le_exp.2 (log_one_sub_le x h0 hlt d)

/-- Product upper bound by the exponential of truncated power sums. -/
lemma prod_le_exp {ι : Type} (D : Finset ι) (x : ι → ℝ) (hx : ∀ g ∈ D, 0 ≤ x g ∧ x g ≤ 1)
    (d : ℕ) :
    ∏ g ∈ D, (1 - x g) ≤
      Real.exp (-∑ k ∈ Finset.range d, (∑ g ∈ D, x g ^ (k + 1)) / (k + 1)) := by
  have : Real.exp (-∑ k ∈ Finset.range d, (∑ g ∈ D, x g ^ (k + 1)) / (k + 1)) =
      ∏ g ∈ D, Real.exp (-∑ k ∈ Finset.range d, x g ^ (k + 1) / (k + 1)) := by
    rw [← Real.exp_sum]; congr 1
    simp only [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_comm
  rw [this]
  apply Finset.prod_le_prod
  · intro g hg; linarith [(hx g hg).2]
  · intro g hg; exact one_sub_le_exp _ (hx g hg).1 (hx g hg).2 d

end OfflineStochMatch.Attenuation.MomAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.MomAux in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - ∏ g ∈ D, (1 - a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  have key := side_lc_two_moments D a p hp ha R c K Θ hR hc hK hΘ hbud
  have ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1 := fun g hg =>
    ⟨(ha g hg).1, (ha g hg).2.trans (Real.exp_le_one_iff.2 (by linarith [(hp g hg).1]))⟩
  -- the full product
  have h1 : ∏ g ∈ D, (1 - a g) ≤
      Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D, a g ^ (k + 1)) / (k + 1)) :=
    prod_le_exp D a ha1 6
  -- the kill integrals
  have h2 : ∑ f ∈ D, p f * a f * (∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g)) ≤
      ∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1,
          Real.exp (-∑ k ∈ Finset.range 6, (∑ g ∈ D.erase f, (v * a g) ^ (k + 1)) / (k + 1)) := by
    apply Finset.sum_le_sum
    intro f hf
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp f hf).1 (ha1 f hf).1)
    apply intervalIntegral.integral_mono_on zero_le_one
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    intro v hv
    exact prod_le_exp (D.erase f) (fun g => v * a g) (fun g hg => by
      have hg' := ha1 g (Finset.mem_of_mem_erase hg)
      exact ⟨mul_nonneg hv.1 hg'.1, by nlinarith [hv.1, hv.2]⟩) 6
  linarith
