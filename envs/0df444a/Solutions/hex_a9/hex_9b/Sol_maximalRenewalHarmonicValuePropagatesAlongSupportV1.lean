-- Prove2me | solution 1 for maximalRenewalHarmonicValuePropagatesAlongSupportV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:40:53.769589+00:00
-- url     : https://prove2.me/submissions/96ad5cdf-d970-47d4-9e93-6ef0a9d9ea82

import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (A : Measure ℝ) [IsProbabilityMeasure A]
    (g : ℝ → ℝ) (hg : Continuous g) (M : ℝ)
    (hRange : ∀ t, 0 ≤ g t ∧ g t ≤ M)
    (hHarm : ∀ x : ℝ, g x = ∫ y, g (x-y) ∂A)
    (s : ℝ) (hs : s ∈ A.support) (x : ℝ) (hx : g x = M) :
    ∀ n : ℕ, g (x - (n : ℝ)*s) = M := by
  have hStep (u : ℝ) (hu : g u = M) : g (u-s) = M := by
    let h (v : ℝ) := g (u-v)
    have hcont : Continuous h := hg.comp (continuous_const.sub continuous_id)
    have hint : Integrable h A := by
      refine (integrable_const M).mono' hcont.measurable.aestronglyMeasurable ?_
      exact Eventually.of_forall (fun v => by
        rw [Real.norm_eq_abs,abs_of_nonneg ((hRange (u-v)).1)]
        exact (hRange (u-v)).2)
    have hInt : (∫ v, h v ∂A) = ∫ _ : ℝ, M ∂A := by simpa using (hHarm u).symm.trans hu
    have hAe : h =ᵐ[A] (fun _ => M) :=
      (integral_eq_iff_of_ae_le hint (integrable_const M) (Eventually.of_forall (fun v => (hRange (u-v)).2))).mp hInt
    by_contra! hn
    have hlt : h s < M := lt_of_le_of_ne (hRange (u-s)).2 hn
    have hnhood : {v | h v < M} ∈ 𝓝 s := hcont.continuousAt (Iio_mem_nhds hlt)
    have hp := (Measure.mem_support_iff_forall s).1 hs _ hnhood
    have hNull : A {v | h v < M} = 0 := by
      apply measure_mono_null (t := {v | ¬h v = M}) (fun v hv => ne_of_lt hv)
      exact ae_iff.mp hAe
    exact hp.ne' hNull
  intro n
  induction n with
  | zero => simpa using hx
  | succ n hn =>
    have hh := hStep (x-(n:ℝ)*s) hn
    have he : x-((n+1:ℕ):ℝ)*s = (x-(n:ℝ)*s)-s := by
      simp only [Nat.cast_add,Nat.cast_one]
      ring
    rwa [he]
