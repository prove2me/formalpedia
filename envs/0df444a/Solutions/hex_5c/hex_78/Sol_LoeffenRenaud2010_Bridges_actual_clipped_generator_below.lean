-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_clipped_generator_below
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:51:43.043422+00:00
-- url     : https://prove2.me/submissions/16be301d-3b3e-4ecf-bc77-61daee95d850

import Theorems.hex_e1.hex_99.Thm_LoeffenRenaud2010_Bridges_barrier_clip_derivative
import Theorems.hex_9d.hex_0a.Thm_LoeffenRenaud2010_Bridges_barrier_clip_second_at_minimum
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (g : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (htan : HasDerivAt g 1 b)
    (hD : ∀ t > 0, t < b → DifferentiableAt ℝ g t)
    (h2 : X.σ ≠ 0 → DifferentiableAt ℝ (deriv g) b)
    (hmin : ∀ᶠ t in 𝓝 b, 1 ≤ deriv g t) :
    let v := fun t => if t ≤ b then g t else t-b+g b
    ∀ x > 0, x ≤ b → X.GeneratorIntegrable g x →
      X.GeneratorIntegrable v x ∧ X.generator v x=X.generator g x := by
  let v := fun t => if t ≤ b then g t else t-b+g b
  change ∀ x > 0, x ≤ b → X.GeneratorIntegrable g x →
      X.GeneratorIntegrable v x ∧ X.generator v x=X.generator g x
  intro x hx hxb hg
  have hd : deriv v x=deriv g x := by
    obtain ⟨hl,hr⟩ := LoeffenRenaud2010.Bridges.barrier_clip_derivative g b htan hD
    rcases eq_or_lt_of_le hxb with h|h
    · subst x
      exact (hr b le_rfl).deriv.trans htan.deriv.symm
    · exact (hl x hx h).deriv
  have hcurv : X.σ^2/2*iteratedDeriv 2 v x=X.σ^2/2*iteratedDeriv 2 g x := by
    by_cases hσ : X.σ=0
    · simp [hσ]
    · rcases eq_or_lt_of_le hxb with h|h
      · subst x
        obtain ⟨hg0,hv0⟩ := LoeffenRenaud2010.Bridges.barrier_clip_second_at_minimum
          g b hb htan hD (h2 hσ) hmin
        rw [hg0,hv0]
      · congr 1
        apply Filter.EventuallyEq.iteratedDeriv_eq 2
        filter_upwards [Iio_mem_nhds h] with z hz
        exact if_pos (mem_Iio.mp hz).le
  have hj : EqOn (SpectrallyNegativeLevy.generatorIntegrand v x)
      (SpectrallyNegativeLevy.generatorIntegrand g x) (Iio (0 : ℝ)) := by
    intro y hy
    have hh : x+y ≤ b := (add_le_of_nonpos_right (mem_Iio.mp hy).le).trans hxb
    simp [SpectrallyNegativeLevy.generatorIntegrand,v,hxb,hh,hd]
  refine ⟨(integrableOn_congr_fun hj measurableSet_Iio).mpr hg,?_⟩
  rw [SpectrallyNegativeLevy.generator,SpectrallyNegativeLevy.generator,hcurv,hd,
    setIntegral_congr_fun measurableSet_Iio hj]
