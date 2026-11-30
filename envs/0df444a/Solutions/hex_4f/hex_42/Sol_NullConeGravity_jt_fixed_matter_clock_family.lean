-- Prove2me | solution 1 for NullConeGravity.jt_fixed_matter_clock_family
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:22:24.617793+00:00
-- url     : https://prove2.me/submissions/b56f9d3b-96dd-43c1-aed9-6cd5b17e96bb

import Theorems.hex_f7.hex_10.Thm_XerothNullConeClock_jt_clock_phase_preparations
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Complex AddCircle
open scoped Interval ComplexConjugate InnerProductSpace

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ℓ : ℝ) (hℓ : 0 < ℓ) (h : ℝ → ℂ)
    (hh : Continuous h) (compact : HasCompactSupport h)
    (normalization : (∫ u in (0 : ℝ)..ℓ, ‖h u‖ ^ 2) = 1)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    let μ : Measure ℝ := volume.restrict (Ioc 0 ℓ)
    let F := fun u => ∫ v in (0 : ℝ)..u, ‖h v‖ ^ 2
    ∃ ψ : ℤ → Lp H 2 μ,
      Orthonormal ℂ ψ ∧
      (∀ n, ∀ᵐ u ∂μ, ψ n u = (h u * fourier n (F u : AddCircle (1 : ℝ))) • ξ) ∧
      (∀ n (s : Set ℝ), (∫ u in s, ‖ψ n u‖ ^ 2 ∂μ) = ∫ u in s, ‖h u‖ ^ 2 ∂μ) ∧
      ¬ FiniteDimensional ℂ (Lp H 2 μ) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 ℓ)
  let F := fun u => ∫ v in (0 : ℝ)..u, ‖h v‖ ^ 2
  have hc : Continuous (fun u => ‖h u‖ ^ 2) := hh.norm.pow 2
  have hderiv (x : ℝ) : HasDerivAt F (‖h x‖ ^ 2) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have phase_data := XerothNullConeClock.jt_clock_phase_preparations 0 ℓ h F hh
    (by simp [F]) normalization (fun x _ => hderiv x)
  let phase := fun (n : ℤ) (u : ℝ) => h u * fourier n (F u : AddCircle (1 : ℝ))
  let g := fun (n : ℤ) (u : ℝ) => phase n u • ξ
  have gnorm (n : ℤ) (u : ℝ) : ‖g n u‖ = ‖h u‖ := by
    simp only [g, norm_smul, hξ, mul_one, phase]
    exact phase_data.1 n u
  have hcontF : Continuous F := (intervalIntegral.differentiable_integral_of_continuous hc).continuous
  have g_cont (n : ℤ) : Continuous (g n) :=
    (hh.mul ((map_continuous (fourier n : C(AddCircle (1 : ℝ), ℂ))).comp
      ((AddCircle.continuous_mk' 1).comp hcontF))).smul continuous_const
  have hmem : MemLp h 2 μ := hh.memLp_of_hasCompactSupport compact
  have gmem (n : ℤ) : MemLp (g n) 2 μ :=
    hmem.congr_norm (g_cont n).aestronglyMeasurable (ae_of_all _ (fun u => (gnorm n u).symm))
  let ψ : ℤ → Lp H 2 μ := fun n => (gmem n).toLp (g n)
  have reps (n : ℤ) : ∀ᵐ u ∂μ, ψ n u = g n u := (gmem n).coeFn_toLp
  have horth : Orthonormal ℂ ψ := by
    apply orthonormal_iff_ite.mpr
    intro m n
    rw [MeasureTheory.L2.inner_def]
    calc
      _ = ∫ u, conj (phase m u) * (phase n u) ∂μ := by
        apply integral_congr_ae
        filter_upwards [reps m, reps n] with u hm hn
        rw [hm, hn]
        simp [g, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ, mul_comm]
      _ = ∫ u in (0 : ℝ)..ℓ, conj (phase m u) * phase n u :=
        (intervalIntegral.integral_of_le hℓ.le).symm
      _ = _ := phase_data.2 m n
  refine ⟨ψ, horth, reps, ?_, ?_⟩
  · intro n s
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (reps n)] with u hu
    rw [hu, gnorm]
  · intro hfinite
    letI := hfinite
    exact Module.Finite.not_linearIndependent_of_infinite ψ horth.linearIndependent
