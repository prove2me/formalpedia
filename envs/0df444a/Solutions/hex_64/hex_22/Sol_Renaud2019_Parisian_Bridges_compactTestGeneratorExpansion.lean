-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.compactTestGeneratorExpansion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:44.623643+00:00
-- url     : https://prove2.me/submissions/16db2160-a3bc-4302-a16b-96af8b2c76f6

import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ)
    (R A : ℝ) (hR : 0 < R) (hA : R ≤ A)
    (hf : ContDiff ℝ 2 f)
    (hleft : ∀ y ≤ -A, f y = 0) (hright : ∀ y ≥ A, f y = 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc (-R) R,
      |(∫ ω, f (y+L.X h.toNNReal ω) ∂P)-f y-h*L.generator f y| ≤ h*ε := by
  let g (y : ℝ) := f (y-R)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.sub contDiff_const)
  have hAz : 0 < A+R := by linarith
  have hg0 : ∀ y ≤ -(A+R), g y = 0 := by
    intro y hy
    exact hleft _ (by linarith)
  intro ε hε
  have h := Noba2018.Periodic.discounted_capped_transition_of_shift L 0 (A+R) (A+R)
    le_rfl hAz hAz g hg hg0 ε hε
  filter_upwards [h] with t ht
  intro y hy
  have hy' : y+R ∈ Icc (0:ℝ) (A+R) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H := ht (y+R) hy'
  have he (ω : Ω) : g (min (y+R+L.X t.toNNReal ω) (A+R+1)) = f (y+L.X t.toNNReal ω) := by
    by_cases h : y+R+L.X t.toNNReal ω ≤ A+R+1
    · simp only [min_eq_left h,g]
      congr 1
      ring
    · rw [min_eq_right (le_of_not_ge h)]
      change f (A+R+1-R) = f (y+L.X t.toNNReal ω)
      rw [hright _ (by linarith),hright _ (by linarith)]
  simp_rw [he] at H
  have hval : g (y+R) = f y := by simp [g]
  have hgen : Noba2018.Periodic.discountedGenerator L 0 g (y+R) = L.generator f y := by
    rw [show Noba2018.Periodic.discountedGenerator L 0 g (y+R) =
      Noba2018.Periodic.discountedGenerator L 0 f y from
        Noba2018.Periodic.generator_translate_test L f 0 R y]
    simp [Noba2018.Periodic.discountedGenerator]
  simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul,hval,hgen] using H
