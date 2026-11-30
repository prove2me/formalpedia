-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_comp_arg
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T17:02:57.941282+00:00
-- url     : https://prove2.me/submissions/4407f7f4-fa1b-44a3-a2bb-d513f990254b

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars



namespace FiniteEnergyPlane

open Complex
open scoped Real ContDiff

/-- A `1`-periodic `C^n` map `f : ℝ → F`, read through the angle, `z ↦ f (arg z / 2π)`, is `C^n`
on `ℂ \ {0}`. -/
theorem contDiffOn_comp_arg_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : ℝ → F} (hf : ContDiff ℝ n f) (hper : Function.Periodic f 1) :
    ContDiffOn ℝ n (fun z : ℂ => f (Complex.arg z / (2 * π))) {0}ᶜ := by
  intro z₀ hz₀
  have hz₀' : z₀ ≠ 0 := hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  set c : ℂ := (starRingEnd ℂ) z₀
  have hc : c ≠ 0 := by simpa [c] using hz₀'
  have hslit : z₀ * c ∈ slitPlane := by
    have : z₀ * c = ((Complex.normSq z₀ : ℝ) : ℂ) := by
      simp [c, Complex.mul_conj]
    rw [this]
    exact ofReal_mem_slitPlane.2 (Complex.normSq_pos.2 hz₀')
  have hev : ∀ᶠ z in nhds z₀, z * c ∈ slitPlane ∧ z ≠ 0 := by
    have h1 : ∀ᶠ z in nhds z₀, z * c ∈ slitPlane :=
      ((continuous_id.mul continuous_const).continuousAt (x := z₀)).preimage_mem_nhds
        (isOpen_slitPlane.mem_nhds hslit)
    exact h1.and (isOpen_compl_singleton.mem_nhds hz₀')
  set g : ℂ → F := fun z => f ((Complex.log (z * c)).im / (2 * π) + Complex.arg z₀ / (2 * π))
  have heq : (fun z : ℂ => f (Complex.arg z / (2 * π))) =ᶠ[nhds z₀] g := by
    filter_upwards [hev] with z hz
    have hzc : z * c ≠ 0 := slitPlane_ne_zero hz.1
    have hang : ((Complex.arg z : ℝ) : Real.Angle) =
        ((Complex.arg (z * c) + Complex.arg z₀ : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, arg_mul_coe_angle hz.2 hc, arg_conj_coe_angle]
      abel
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang)
    simp only [g, Complex.log_im]
    have : Complex.arg z / (2 * π) =
        (Complex.arg (z * c) / (2 * π) + Complex.arg z₀ / (2 * π)) + (k : ℝ) * 1 := by
      field_simp
      linarith
    rw [this, hper.int_mul k]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hlog : ContDiffAt ℝ n (fun z : ℂ => Complex.log (z * c)) z₀ :=
    ((contDiffAt_log hslit).restrict_scalars ℝ).comp z₀
      ((contDiff_id.mul contDiff_const).contDiffAt)
  have him : ContDiffAt ℝ n (fun z : ℂ => (Complex.log (z * c)).im / (2 * π) +
      Complex.arg z₀ / (2 * π)) z₀ :=
    ((Complex.imCLM.contDiff.contDiffAt.comp z₀ hlog).div_const _).add contDiffAt_const
  exact hf.contDiffAt.comp z₀ him

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped Real ContDiff

theorem solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : ℝ → F} (hf : ContDiff ℝ n f) (hper : Function.Periodic f 1) :
    ContDiffOn ℝ n (fun z : ℂ => f (Complex.arg z / (2 * π))) {0}ᶜ :=
  contDiffOn_comp_arg_aux hf hper
