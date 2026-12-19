-- Prove2me | solution 2 for mo_345048
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:37.353709+00:00
-- url     : https://prove2.me/submissions/a5b3ab93-2711-4d94-a2b4-b5b86a1b47fd

import Mathlib

/-!
# A holomorphic square root of a real-modular function is modular up to a unit constant
Source: https://mathoverflow.net/questions/345048
The asker has a real function `Z(tau)` with `Z(tau+1) = Z(tau)` and `Z(-1/tau) = |tau|^k Z(tau)` and
asks, in the case `N = 1` of `Z = |f|^2` with `f` holomorphic on the upper half plane, whether `f` can be
anything other than a modular form of weight `k/2` (he believes it cannot).
Claim: if `f` is holomorphic on the upper half plane, not identically zero, and `Z = |f|^2` has the two
transformation laws, then `f(tau+1) = c1 f(tau)` and `f(-1/tau) = c2 tau^(k/2) f(tau)` with constants
`c1, c2` of modulus one. So `f` is a modular form of weight `k/2` exactly up to a unitary multiplier
system (which cannot be removed in general: the Dedekind eta function has such a multiplier).
-/

/-!
Two holomorphic functions of equal modulus on the upperHalfPlane half-plane differ by a
constant of modulus one, provided one of them is not identically zero. Apply
this fact to the translation and inversion transformation laws.
-/

section

open Set Filter Topology

private def upperHalfPlane : Set ℂ := {z : ℂ | 0 < z.im}

private lemma isOpen_upper : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma convex_upper : Convex ℝ upperHalfPlane := by
  intro x hx y hy a b ha hb hab
  change 0 < x.im at hx
  change 0 < y.im at hy
  show 0 < (a • x + b • y).im
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.eq_or_lt with h | h
  · subst a
    rw [zero_add] at hab
    simpa [hab] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

private lemma isPreconnected_upper : IsPreconnected upperHalfPlane :=
  convex_upper.isPreconnected

private lemma upper_ne_zero {z : ℂ} (hz : z ∈ upperHalfPlane) : z ≠ 0 := by
  intro h
  subst z
  exact (lt_irrefl (0 : ℝ)) hz

private lemma inversion_mem_upper {z : ℂ} (hz : z ∈ upperHalfPlane) :
    -1 / z ∈ upperHalfPlane := by
  have hn := upper_ne_zero hz
  change 0 < z.im at hz
  change 0 < ((-1 : ℂ) / z).im
  rw [Complex.div_im]
  have hpos : 0 < z.im / Complex.normSq z := div_pos hz (Complex.normSq_pos.mpr hn)
  have heq : (-1 : ℂ).im * z.re / Complex.normSq z - (-1 : ℂ).re * z.im / Complex.normSq z =
      z.im / Complex.normSq z := by
    simp only [Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re]
    ring
  rw [heq]
  exact hpos

private lemma eq_const_mul_of_norm_eq {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g upperHalfPlane) (hh : DifferentiableOn ℂ h upperHalfPlane)
    (he : ∀ z ∈ upperHalfPlane, ‖g z‖ = ‖h z‖)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlane) (h₀ : h z₀ ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ upperHalfPlane, g z = c * h z := by
  have hc : ContinuousAt h z₀ :=
    (hh.differentiableAt (isOpen_upper.mem_nhds hz₀)).continuousAt
  have hne : {z | h z ≠ 0} ∈ 𝓝 z₀ :=
    hc (show ({0} : Set ℂ)ᶜ ∈ 𝓝 (h z₀) from
      isClosed_singleton.isOpen_compl.mem_nhds h₀)
  have hnh : upperHalfPlane ∩ {z | h z ≠ 0} ∈ 𝓝 z₀ :=
    inter_mem (isOpen_upper.mem_nhds hz₀) hne
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnh
  have hu : Metric.ball z₀ r ⊆ upperHalfPlane := fun _ hz => (hsub hz).1
  have hn : ∀ z ∈ Metric.ball z₀ r, h z ≠ 0 := fun _ hz => (hsub hz).2
  let q : ℂ → ℂ := fun z => g z / h z
  have hq : DifferentiableOn ℂ q (Metric.ball z₀ r) :=
    (hg.mono hu).div (hh.mono hu) hn
  have hone : ∀ z ∈ Metric.ball z₀ r, ‖q z‖ = 1 := by
    intro z hz
    unfold q
    rw [norm_div, he z (hu hz), div_self (norm_ne_zero_iff.mpr (hn z hz))]
  have hcenter : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  have hmax : IsMaxOn (fun z => ‖q z‖) (Metric.ball z₀ r) z₀ := by
    intro z hz
    exact ((hone z hz).trans (hone z₀ hcenter).symm).le
  have hconst : EqOn q (fun _ => q z₀) (Metric.ball z₀ r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball z₀ r).isPreconnected Metric.isOpen_ball hq hcenter hmax
  have hlocal : g =ᶠ[𝓝 z₀] (fun z => q z₀ * h z) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    exact (div_eq_iff (hn z hz)).mp (hconst hz)
  have hmul : DifferentiableOn ℂ (fun z => q z₀ * h z) upperHalfPlane :=
    (differentiableOn_const (q z₀)).mul hh
  have heq := (hg.analyticOnNhd isOpen_upper).eqOn_of_preconnected_of_eventuallyEq
    (hmul.analyticOnNhd isOpen_upper) isPreconnected_upper hz₀ hlocal
  exact ⟨q z₀, hone z₀ hcenter, fun _ hz => heq hz⟩

theorem solution : ∀ (k : ℝ) (Z : ℂ → ℝ) (f : ℂ → ℂ),
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
    (∃ z : ℂ, 0 < z.im ∧ f z ≠ 0) →
    (∀ z : ℂ, 0 < z.im → Z z = ‖f z‖ ^ 2) →
    (∀ z : ℂ, 0 < z.im → Z (z + 1) = Z z) →
    (∀ z : ℂ, 0 < z.im → Z (-1 / z) = ‖z‖ ^ k * Z z) →
    ∃ c₁ c₂ : ℂ, ‖c₁‖ = 1 ∧ ‖c₂‖ = 1 ∧
      ∀ z : ℂ, 0 < z.im →
        f (z + 1) = c₁ * f z ∧ f (-1 / z) = c₂ * z ^ ((k / 2 : ℝ) : ℂ) * f z := by
  intro k Z f hf hnon hZ hT hS
  obtain ⟨z₀, hz₀, hf₀⟩ := hnon
  have ht : MapsTo (fun z : ℂ => z + 1) upperHalfPlane upperHalfPlane := by
    intro z hz
    change 0 < (z + 1).im
    simpa using (show 0 < z.im from hz)
  have dt : DifferentiableOn ℂ (fun z : ℂ => z + 1) upperHalfPlane := by
    fun_prop
  have nt : ∀ z ∈ upperHalfPlane, ‖f (z + 1)‖ = ‖f z‖ := by
    intro z hz
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← hZ (z + 1) (ht hz), hT z hz, hZ z hz]
  obtain ⟨c₁, hc₁, h₁⟩ :=
    eq_const_mul_of_norm_eq (hf.comp dt ht) hf nt hz₀ hf₀
  have hi : MapsTo (fun z : ℂ => -1 / z) upperHalfPlane upperHalfPlane :=
    fun _ hz => inversion_mem_upper hz
  have di : DifferentiableOn ℂ (fun z : ℂ => -1 / z) upperHalfPlane :=
    (differentiableOn_const (-1 : ℂ)).div differentiableOn_id (fun _ hz => upper_ne_zero hz)
  let p : ℂ → ℂ := fun z => z ^ ((k / 2 : ℝ) : ℂ)
  have dp : DifferentiableOn ℂ p upperHalfPlane := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold p
    apply DifferentiableAt.cpow
    · fun_prop
    · fun_prop
    · exact Or.inr (ne_of_gt (show 0 < z.im from hz))
  have np : ∀ z ∈ upperHalfPlane, ‖p z‖ = ‖z‖ ^ (k / 2) := by
    intro z hz
    have hn := upper_ne_zero hz
    unfold p
    rw [Complex.cpow_def_of_ne_zero hn, Complex.norm_exp, Complex.mul_re,
      Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hn)]
  have hp₀ : p z₀ ≠ 0 := by
    unfold p
    rw [Complex.cpow_def_of_ne_zero (upper_ne_zero hz₀)]
    exact Complex.exp_ne_zero _
  have ni : ∀ z ∈ upperHalfPlane, ‖f (-1 / z)‖ = ‖p z * f z‖ := by
    intro z hz
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← hZ (-1 / z) (hi hz), hS z hz, hZ z hz, norm_mul, mul_pow, np z hz,
      sq (‖z‖ ^ (k / 2)), ← Real.rpow_add (norm_pos_iff.mpr (upper_ne_zero hz)),
      add_halves]
  obtain ⟨c₂, hc₂, h₂⟩ :=
    eq_const_mul_of_norm_eq (hf.comp di hi) (dp.mul hf) ni hz₀ (mul_ne_zero hp₀ hf₀)
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro z hz
  exact ⟨h₁ z hz, (h₂ z hz).trans (mul_assoc c₂ (p z) (f z)).symm⟩

end
