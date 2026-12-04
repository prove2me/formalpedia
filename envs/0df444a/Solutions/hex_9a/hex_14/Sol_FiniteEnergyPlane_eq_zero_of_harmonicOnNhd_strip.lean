-- Prove2me | solution 1 for FiniteEnergyPlane.eq_zero_of_harmonicOnNhd_strip
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T11:47:15.84621+00:00
-- url     : https://prove2.me/submissions/d115e300-646f-4131-b231-00bacfc29fc6

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv



set_option autoImplicit false

namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff Real

theorem eq_zero_of_harmonicOnNhd_strip_aux (a : ℂ → ℝ)
    (ha : ContDiffOn ℝ 1 a {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hharm : InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im ∧ z.im < π})
    (h0 : ∀ x : ℝ, a x = 0 ∧ a (x + π * Complex.I) = 0) (C : ℝ)
    (hC : ∀ z : ℂ, 0 < z.im → z.im < π → ‖fderiv ℝ a z‖ ≤ C) :
    ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → a z = 0 := by
  set K : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ π} with hK
  set U : Set ℂ := {z | 0 < z.im ∧ z.im < π} with hU
  have hUeq : U = Complex.im ⁻¹' Ioo 0 π := rfl
  have hKeq : K = Complex.im ⁻¹' Icc 0 π := rfl
  have hUo : IsOpen U := by rw [hUeq]; exact isOpen_Ioo.preimage Complex.continuous_im
  have hUK : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hcl : closure U = K := by
    rw [hUeq, Complex.closure_preimage_im, closure_Ioo Real.pi_pos.ne]; rfl
  have hKn : ∀ z ∈ U, K ∈ 𝓝 z := fun z hz => Filter.mem_of_superset (hUo.mem_nhds hz) hUK
  have hz₀ : Complex.I * (π / 2 : ℝ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]
  have hKc : Convex ℝ K := by
    rw [hKeq]; exact (convex_Icc 0 π).is_linear_preimage Complex.imLm.isLinear
  have hUc : Convex ℝ U := by
    rw [hUeq]; exact (convex_Ioo 0 π).is_linear_preimage Complex.imLm.isLinear
  have hKu : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex hKc ⟨_, interior_maximal hUK hUo hz₀⟩
  set L : ℂ → (ℂ →L[ℝ] ℝ) := fun z => fderivWithin ℝ a K z with hLdef
  have hLc : ContinuousOn L K := ha.continuousOn_fderivWithin hKu le_rfl
  have hLU : ∀ z ∈ U, L z = fderiv ℝ a z := fun z hz => fderivWithin_of_mem_nhds (hKn z hz)
  have hdK : ∀ z ∈ K, HasFDerivWithinAt a (L z) K z := fun z hz =>
    (ha.differentiableOn one_ne_zero z hz).hasFDerivWithinAt
  have hdU : ∀ z ∈ U, HasFDerivAt a (L z) z := fun z hz =>
    (hdK z (hUK hz)).hasFDerivAt (hKn z hz)
  -- the horizontal derivative vanishes on both edges
  have hedge : ∀ z : ℂ, z.im = 0 ∨ z.im = π → L z 1 = 0 := by
    intro z hzi
    have hzK : z ∈ K := by
      rcases hzi with h | h <;> refine ⟨?_, ?_⟩ <;> rw [h] <;> linarith [Real.pi_pos]
    have hp : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add z
      simpa using this
    have hmaps : MapsTo (fun t : ℝ => z + (t : ℂ)) univ K := fun t _ => by
      simpa [hK] using hzK
    have hdz : HasFDerivWithinAt a (L z) K ((fun t : ℝ => z + (t : ℂ)) 0) := by
      simpa using hdK z hzK
    have hcomp := hdz.comp_hasDerivWithinAt (0 : ℝ) (hp.hasDerivWithinAt (s := univ)) hmaps
    have hzero : (a ∘ fun t : ℝ => z + (t : ℂ)) = fun _ => (0 : ℝ) := by
      funext t
      simp only [Function.comp_apply]
      rcases hzi with h | h
      · have : z + (t : ℂ) = ((z.re + t : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [h]
        rw [this]; exact (h0 _).1
      · have : z + (t : ℂ) = ((z.re + t : ℝ) : ℂ) + π * Complex.I := by
          apply Complex.ext <;> simp [h]
        rw [this]; exact (h0 _).2
    rw [hzero, hasDerivWithinAt_univ] at hcomp
    exact (hcomp.unique (hasDerivAt_const _ _)).trans rfl
  -- the holomorphic function ∂ₛa - i ∂ₜa
  set G : ℂ → ℂ := fun z => ((L z 1 : ℝ) : ℂ) - Complex.I * ((L z Complex.I : ℝ) : ℂ) with hG
  have hGU : ∀ z ∈ U, DifferentiableAt ℂ G z := by
    intro z hz
    refine (HarmonicAt.differentiableAt_complex_partial (hharm z hz)).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hz] with y hy
    simp only [hG, hLU y hy]
  have hGc : ContinuousOn G K := by
    have h1 : ContinuousOn (fun z => L z 1) K := hLc.clm_apply continuousOn_const
    have h2 : ContinuousOn (fun z => L z Complex.I) K := hLc.clm_apply continuousOn_const
    exact (Complex.continuous_ofReal.comp_continuousOn h1).sub
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h2))
  have hGre : ∀ z, (G z).re = L z 1 := fun z => by simp [hG]
  have hGim : ∀ z, (G z).im = -L z Complex.I := fun z => by simp [hG]
  have hGbd : ∀ z ∈ U, ‖G z‖ ≤ 2 * C := by
    intro z hz
    have hL := hC z hz.1 hz.2
    rw [← hLU z hz] at hL
    have e1 : |L z 1| ≤ C := by
      have := (L z).le_opNorm 1; simp at this; linarith [norm_nonneg (L z)]
    have e2 : |L z Complex.I| ≤ C := by
      have := (L z).le_opNorm Complex.I; simp at this; linarith [norm_nonneg (L z)]
    calc ‖G z‖ ≤ ‖((L z 1 : ℝ) : ℂ)‖ + ‖Complex.I * ((L z Complex.I : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |L z 1| + |L z Complex.I| := by simp
      _ ≤ 2 * C := by linarith
  -- Phragmén–Lindelöf for exp(± G)
  have hPL : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ z ∈ K, Real.exp (σ * L z 1) ≤ 1 := by
    intro σ hσ z hz
    have hfd : DiffContOnCl ℂ (fun z => Complex.exp ((σ : ℂ) * G z)) (Complex.im ⁻¹' Ioo 0 π) := by
      refine ⟨fun y hy => ?_, ?_⟩
      · exact ((((hGU y hy).const_mul (σ : ℂ)).cexp)).differentiableWithinAt
      · rw [← hUeq, hcl]
        exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hGc)
    have hσb : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have hB : ∃ c < π / (π - 0), ∃ B, (fun z => Complex.exp ((σ : ℂ) * G z)) =O[comap (_root_.abs ∘ Complex.re) atTop ⊓ 𝓟 (Complex.im ⁻¹' Ioo 0 π)]
        fun z => Real.exp (B * Real.exp (c * |z.re|)) := by
      refine ⟨0, by rw [sub_zero, div_self Real.pi_ne_zero]; norm_num, 2 * C, ?_⟩
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [inf_le_right (a := comap (_root_.abs ∘ Complex.re) atTop)
        (mem_principal_self (Complex.im ⁻¹' Ioo 0 π))] with y hy
      rw [Complex.norm_exp, zero_mul, Real.exp_zero, mul_one, one_mul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have hre : ((σ : ℂ) * G y).re = σ * (G y).re := by simp
      rw [hre]
      have h1 : |σ * (G y).re| ≤ ‖G y‖ := by
        rw [abs_mul, hσb, one_mul]; exact Complex.abs_re_le_norm _
      have h2 := hGbd y hy
      linarith [le_abs_self (σ * (G y).re)]
    have hle : ∀ y : ℂ, y.im = 0 ∨ y.im = π → ‖Complex.exp ((σ : ℂ) * G y)‖ ≤ 1 := by
      intro y hy
      rw [Complex.norm_exp]
      have : ((σ : ℂ) * G y).re = σ * L y 1 := by simp [hGre]
      rw [this, hedge y hy, mul_zero, Real.exp_zero]
    have h := PhragmenLindelof.horizontal_strip hfd hB (fun y hy => hle y (Or.inl hy))
      (fun y hy => hle y (Or.inr hy)) hz.1 hz.2
    rw [Complex.norm_exp] at h
    have : ((σ : ℂ) * G z).re = σ * L z 1 := by simp [hGre]
    rwa [this] at h
  have hLs : ∀ z ∈ K, L z 1 = 0 := by
    intro z hz
    have h1 := hPL 1 (Or.inl rfl) z hz
    have h2 := hPL (-1) (Or.inr rfl) z hz
    rw [Real.exp_le_one_iff] at h1 h2
    linarith
  -- G has zero complex derivative on U
  have hG0 : ∀ z ∈ U, deriv G z = 0 := by
    intro z hz
    set d := deriv G z with hd
    have hGd : HasDerivAt G d z := (hGU z hz).hasDerivAt
    have hdir : ∀ v : ℂ, (d * v).re = 0 := by
      intro v
      have he : HasDerivAt (fun w : ℂ => G (z + w * v)) (d * v) ((0 : ℝ) : ℂ) := by
        have hp : HasDerivAt (fun w : ℂ => z + w * v) v ((0 : ℝ) : ℂ) := by
          simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const v).const_add z
        have hGd' : HasDerivAt G d (z + ((0 : ℝ) : ℂ) * v) := by simpa using hGd
        have := hGd'.comp ((0 : ℝ) : ℂ) hp
        simpa [Function.comp_def, mul_comm] using this
      have hr := he.real_of_complex
      have hev : (fun x : ℝ => (G (z + (x : ℂ) * v)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
        have hcont : Continuous fun x : ℝ => z + (x : ℂ) * v := by fun_prop
        have hz' : U ∈ 𝓝 (z + ((0 : ℝ) : ℂ) * v) := by
          rw [show z + ((0 : ℝ) : ℂ) * v = z by simp]; exact hUo.mem_nhds hz
        have : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), z + ((x : ℝ) : ℂ) * v ∈ U :=
          hcont.continuousAt.preimage_mem_nhds hz'
        filter_upwards [this] with x hx
        rw [hGre, hLs _ (hUK hx)]
      have := hr.congr_of_eventuallyEq hev.symm
      simpa using this.unique (hasDerivAt_const _ _)
    apply Complex.ext
    · simpa using hdir 1
    · have := hdir Complex.I
      simp at this
      simpa using this
  -- G is constant on U
  have hGconst : ∀ z ∈ U, G z = G (Complex.I * (π / 2 : ℝ)) := by
    intro z hz
    refine IsOpen.is_const_of_fderiv_eq_zero (𝕜 := ℂ) hUo hUc.isPreconnected
      (fun y hy => (hGU y hy).differentiableWithinAt) (fun y hy => ?_) hz hz₀
    have := (hGU y hy).hasDerivAt
    rw [hG0 y hy] at this
    simpa using this.hasFDerivAt.fderiv
  set β : ℝ := -(G (Complex.I * (π / 2 : ℝ))).im with hβ
  have hLt : ∀ z ∈ U, L z Complex.I = β := by
    intro z hz
    have := hGim z
    rw [hGconst z hz] at this
    simp only [hβ]; linarith
  -- the vertical slope vanishes
  have hβ0 : β = 0 := by
    set f : ℝ → ℝ := fun t => a ((t : ℂ) * Complex.I) with hf
    have hfc : ContinuousOn f (Icc 0 π) := by
      refine ha.continuousOn.comp (by fun_prop) fun t ht => ?_
      simpa [hK] using ht
    have hfd : ∀ t ∈ Ioo 0 π, HasDerivAt f β t := by
      intro t ht
      have hzU : (t : ℂ) * Complex.I ∈ U := by simpa [hU] using ht
      have hp : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
      have := (hdU _ hzU).comp_hasDerivAt t hp
      rw [hLt _ hzU] at this
      exact this
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => β) Real.pi_pos hfc hfd
    have e0 : f 0 = 0 := by simpa [hf] using (h0 0).1
    have eπ : f π = 0 := by simpa [hf] using (h0 0).2
    rw [e0, eπ, sub_zero, zero_div] at hc
    exact hc
  -- a is constant on U, hence zero on K
  have hDa : ∀ z ∈ U, fderiv ℝ a z = 0 := by
    intro z hz
    rw [← hLU z hz]
    refine ContinuousLinearMap.ext fun w => ?_
    have hw : w = (w.re : ℂ) * 1 + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hw]
    have hs : ((w.re : ℂ) * 1 + (w.im : ℂ) * Complex.I) =
        w.re • (1 : ℂ) + w.im • Complex.I := by simp [Complex.real_smul]
    rw [hs, map_add, map_smul, map_smul, hLs z (hUK hz), hLt z hz, hβ0]
    simp
  have haU : ∀ z ∈ U, a z = a (Complex.I * (π / 2 : ℝ)) := fun z hz =>
    IsOpen.is_const_of_fderiv_eq_zero hUo hUc.isPreconnected
      (fun y hy => (hdU y hy).differentiableAt.differentiableWithinAt) (fun y hy => hDa y hy)
      hz hz₀
  have heq : EqOn a (fun _ => a (Complex.I * (π / 2 : ℝ))) K :=
    Set.EqOn.of_subset_closure (s := U) haU ha.continuousOn continuousOn_const hUK hcl.symm.subset
  have hc0 : a (Complex.I * (π / 2 : ℝ)) = 0 := by
    have := heq (show ((0 : ℝ) : ℂ) ∈ K by simp [hK, Real.pi_pos.le])
    beta_reduce at this
    rw [← this]; exact (h0 0).1
  intro z hz hz'
  rw [heq ⟨hz, hz'⟩, hc0]

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff Real

theorem solution (a : ℂ → ℝ)
    (ha : ContDiffOn ℝ 1 a {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hharm : InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im ∧ z.im < π})
    (h0 : ∀ x : ℝ, a x = 0 ∧ a (x + π * Complex.I) = 0) (C : ℝ)
    (hC : ∀ z : ℂ, 0 < z.im → z.im < π → ‖fderiv ℝ a z‖ ≤ C) :
    ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → a z = 0 :=
  eq_zero_of_harmonicOnNhd_strip_aux a ha hharm h0 C hC
