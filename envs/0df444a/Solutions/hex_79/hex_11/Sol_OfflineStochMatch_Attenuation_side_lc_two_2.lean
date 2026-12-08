-- Prove2me | solution 2 for OfflineStochMatch.Attenuation.side_lc_two
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:51:54.016073+00:00
-- url     : https://prove2.me/submissions/eae072f9-ce5a-4b40-881b-5ea224967e6b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_f7.hex_36.Thm_OfflineStochMatch_Attenuation_side_lc_two_lowR
import Theorems.hex_bd.hex_39.Thm_OfflineStochMatch_Attenuation_side_lc_two_cb

namespace OfflineStochMatch.Attenuation.CBAux

/-- `∏ (1 - x_g) ≤ exp(-Σ x_g)` when every `x_g ≤ 1`. -/
lemma prod_one_sub_le_exp {ι : Type} (E : Finset ι) (x : ι → ℝ) (hx : ∀ g ∈ E, x g ≤ 1) :
    ∏ g ∈ E, (1 - x g) ≤ Real.exp (-∑ g ∈ E, x g) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro g hg; linarith [hx g hg]
  · intro g _; linarith [Real.add_one_le_exp (-x g)]

end OfflineStochMatch.Attenuation.CBAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.CBAux in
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
  rcases le_total R (9 / 5) with hlow | hhigh
  · exact side_lc_two_lowR D a p hp ha R c K Θ hR hc hK hΘ hbud hlow
  · have key := side_lc_two_cb D a p hp ha R c K Θ hR hc hK hΘ hbud hhigh
    have ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1 := fun g hg =>
      ⟨(ha g hg).1, (ha g hg).2.trans (Real.exp_le_one_iff.2 (by linarith [(hp g hg).1]))⟩
    have h1 : ∏ g ∈ D, (1 - a g) ≤ Real.exp (-∑ g ∈ D, a g) :=
      prod_one_sub_le_exp D a (fun g hg => (ha1 g hg).2)
    have h2 : ∑ f ∈ D, p f * a f * (∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g)) ≤
        ∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, Real.exp (-(v * ∑ g ∈ D.erase f, a g)) := by
      apply Finset.sum_le_sum
      intro f hf
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp f hf).1 (ha1 f hf).1)
      apply intervalIntegral.integral_mono_on zero_le_one
      · apply Continuous.intervalIntegrable; fun_prop
      · apply Continuous.intervalIntegrable; fun_prop
      intro v hv
      have := prod_one_sub_le_exp (D.erase f) (fun g => v * a g) (fun g hg => by
        have hg' := ha1 g (Finset.mem_of_mem_erase hg)
        nlinarith [hv.1, hv.2])
      rw [Finset.mul_sum] at *
      simpa [Finset.mul_sum] using this
    linarith
