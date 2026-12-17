-- Prove2me | solution 1 for Young.Hybrid.exists_bound_psiSep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:45.051218+00:00
-- url     : https://prove2.me/submissions/36be634e-1b45-4404-a2fe-073614a92e29

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_47.hex_dc.Thm_Young_Hybrid_exists_bound_iteratedFDeriv_of_hasCompactSupport
import Theorems.hex_31.hex_50.Thm_Young_Hybrid_psiSep_eq_zero_of_lt
import Mathlib

/-!
# Separation of variables (blueprint, Lemma 5.2′, stage 5): the Fourier tools

A weight `F(m₁, m₂)` that couples `m₁` and `m₂` is separated by Fourier inversion in the log
variables. We work on `ℂ ≅ ℝ²` as a real inner product space, with `⟪w, z⟫ = w.re z.re + w.im z.im`.

* `fourier_inversion_of_compact`: a smooth compactly supported `f : ℂ → ℂ` satisfies
  `f z = ∫ e(⟪w, z⟫) 𝓕f(w) dw`, with `𝓕f` integrable.
* `one_add_norm_pow_mul_norm_fourier_le`: `(1 + ‖w‖)^4 ‖𝓕f(w)‖ ≤ 136 ∑_{j ≤ 4} ∫ ‖D^j f‖`.
* `integral_norm_le_of_support`: if `‖g‖ ≤ B` and `g` vanishes off a set `S` of finite measure,
  then `∫ ‖g‖ ≤ vol(S) B`.

The weight of the blueprint, `v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}`, is `fSep` at the point
`ptSep M V m₁ m₂ = log(m₂/M) + iζ`, `ζ = (log(m₁/m₂) - log(1 + R/16))/min(R, 1)`, `R = V/M`
(`fSep_ptSep`). In these coordinates the weight is supported in a fixed box and all its
derivatives up to order 4 are `≪ (1 + |s|)^4`, uniformly in `M`, `V` (`exists_bound_fSep`). So:

* `separation`: `fSep = 𝓕⁻(𝓕 fSep)`, `𝓕 fSep` is integrable, and
  `(1 + ‖w‖)^4 |𝓕 fSep(w)| ≤ C (1 + |s|)^4` for `0 ≤ Re s ≤ 2`.

Since `e(⟪w, ptSep⟫) = (m₂/M)^{2πi w.re} ((m₁/m₂)/(1 + R/16))^{2πi w.im / L}`, this writes the
weight as `∫ H(w) m₂^{iu} (m₁/m₂)^{iτ} dw` with `u = 2π w.re`, `τ = 2π w.im/L` and
`|H| = |𝓕 fSep|`. This is the blueprint's Lemma 5.2′, with `U = 1/L` for the τ-scale; the
`ŵ(T log(m₁/m₂))` factor is kept as the original `t`-integral instead of being folded into the
weight.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid











/-! ### The separated weight

With `R = V/M` and `L = min(R, 1)`, put `x = log(m₂/M)` and `ζ = (log(m₁/m₂) - log(1 + R/16))/L`.
Then `(m₁ - m₂)/V = e^x h(ζ)` with `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, and the weight
`v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}` becomes `fSep(x + iζ)`, a smooth function supported in a
fixed box whose derivatives are `≪ (1 + |s|)^4`, uniformly in `M`, `V` and `T`. -/





















theorem contDiff_expSep (s : ℂ) : ContDiff ℝ ∞ (expSep s) := by
  unfold expSep
  exact Complex.contDiff_exp.comp ((contDiff_const.mul ofRealCLM.contDiff))

theorem iteratedDeriv_expSep (s : ℂ) (n : ℕ) :
    iteratedDeriv n (expSep s) = fun t ↦ (s - 1) ^ n * expSep s t := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have h : HasDerivAt (fun t : ℝ ↦ (s - 1) ^ n * expSep s t) ((s - 1) ^ n * ((s - 1) * expSep s t)) t := by
      unfold expSep
      have h1 : HasDerivAt (fun t : ℝ ↦ (s - 1) * (t : ℂ)) ((s - 1) * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul (s - 1)
      have h2 := h1.cexp
      simpa [mul_comm, mul_assoc, mul_left_comm] using h2.const_mul ((s - 1) ^ n)
    rw [h.deriv]
    ring

theorem norm_expSep (s : ℂ) (t : ℝ) : ‖expSep s t‖ = Real.exp ((s.re - 1) * t) := by
  unfold expSep
  rw [Complex.norm_exp]
  simp

/-- `‖D^i E_s(t)‖ = |s - 1|^i e^{(Re s - 1)t}`. -/
theorem norm_iteratedFDeriv_expSep (s : ℂ) (i : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (expSep s) t‖ = ‖s - 1‖ ^ i * Real.exp ((s.re - 1) * t) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expSep, norm_mul, norm_pow,
    norm_expSep]







theorem tsupport_psiSep_subset {ω₀ : ℝ → ℝ} (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (s : ℂ) :
    tsupport (psiSep ω₀ s) ⊆ Icc (1 / 2) 2 := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_Icc
  by_contra h
  exact hy (psiSep_eq_zero_of_lt hω s h)









































end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- **`‖D^i ψ_s(y)‖ ≤ C (1 + |s|)^4`** for `i ≤ 4` and `0 ≤ Re s ≤ 2`. -/
theorem solution {ω₀ : ℝ → ℝ} (hω₀ : ContDiff ℝ ∞ ω₀)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ∀ i ≤ 4, ∀ y,
      ‖iteratedFDeriv ℝ i (psiSep ω₀ s) y‖ ≤ C * (1 + ‖s‖) ^ 4 := by
  -- bounds for `ω₀` (by compact support) and for `log` on `[1/2, 2]` (by compactness)
  have hωc : HasCompactSupport (fun y ↦ (ω₀ y : ℂ)) :=
    HasCompactSupport.intro isCompact_Icc fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hω h)), Complex.ofReal_zero]
  obtain ⟨Cω, hCω0, hCω⟩ := Young.Hybrid.exists_bound_iteratedFDeriv_of_hasCompactSupport hωc (ofRealCLM.contDiff.comp hω₀) 4
  have hU : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hUd : UniqueDiffOn ℝ (Ioi (0 : ℝ)) := hU.uniqueDiffOn
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun y hy ↦ ne_of_gt hy
  have hK : ∀ i : ℕ, ∃ K, ∀ y ∈ Icc (1 / 2 : ℝ) 2, ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) y‖ ≤ K :=
    fun i ↦ isCompact_Icc.exists_bound_of_continuousOn
      ((hlog.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hUd).mono
        fun y hy ↦ lt_of_lt_of_le (by norm_num) hy.1)
  choose K hKb using hK
  set D : ℝ := 1 + ∑ i ∈ Finset.range 5, |K i|
  have hD1 : 1 ≤ D := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range 5) ↦ abs_nonneg (K i); linarith
  have hKD : ∀ i, 1 ≤ i → i ≤ 4 → ∀ y ∈ Icc (1 / 2 : ℝ) 2,
      ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) y‖ ≤ D ^ i := by
    intro i hi1 hi4 y hy
    refine (hKb i y hy).trans ((le_abs_self _).trans ?_)
    have : |K i| ≤ D := by
      have := Finset.single_le_sum (fun j (_ : j ∈ Finset.range 5) ↦ abs_nonneg (K j))
        (Finset.mem_range.2 (show i < 5 by omega))
      linarith
    exact this.trans (le_self_pow₀ hD1 (by omega))
  refine ⟨16 * Cω * (24 * 3 * D ^ 4), by positivity, ?_⟩
  intro s hs0 hs2 i hi y
  by_cases hy : y ∈ tsupport (psiSep ω₀ s)
  swap
  · have hsub := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := psiSep ω₀ s) i
    rw [Function.notMem_support.1 (fun h ↦ hy (hsub h)), norm_zero]
    positivity
  have hyI := tsupport_psiSep_subset hω s hy
  have hy0 : y ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (by norm_num) hyI.1
  have hlogy : |Real.log y| ≤ 1 := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by norm_num) hyI.1
      have h2 : Real.log (1 / 2) ≥ -1 := by
        rw [one_div, Real.log_inv]
        linarith [Real.log_two_lt_d9]
      linarith
    · have := Real.log_le_log (lt_of_lt_of_le (by norm_num) hyI.1) hyI.2
      linarith [Real.log_two_lt_d9]
  -- the exponential factor
  have hE : ∀ j ≤ i, ‖iteratedFDerivWithin ℝ j (expSep s) univ (Real.log y)‖ ≤ 3 * (1 + ‖s‖) ^ i := by
    intro j hj
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_expSep]
    have h1 : ‖s - 1‖ ^ j ≤ (1 + ‖s‖) ^ i := by
      calc ‖s - 1‖ ^ j ≤ (1 + ‖s‖) ^ j := by
            gcongr
            calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 1 + ‖s‖ := by rw [norm_one, add_comm]
        _ ≤ (1 + ‖s‖) ^ i := pow_le_pow_right₀ (by linarith [norm_nonneg s]) hj
    have h2 : Real.exp ((s.re - 1) * Real.log y) ≤ 3 := by
      have : (s.re - 1) * Real.log y ≤ 1 := by
        have ha : |s.re - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        calc (s.re - 1) * Real.log y ≤ |(s.re - 1) * Real.log y| := le_abs_self _
          _ = |s.re - 1| * |Real.log y| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul ha hlogy (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      calc Real.exp ((s.re - 1) * Real.log y) ≤ Real.exp 1 := Real.exp_le_exp.2 this
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc ‖s - 1‖ ^ j * Real.exp ((s.re - 1) * Real.log y) ≤ (1 + ‖s‖) ^ i * 3 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 3 * (1 + ‖s‖) ^ i := by ring
  -- Faà di Bruno for `E_s ∘ log` on `Ioi 0`
  have hcomp : ∀ b ≤ i, ‖iteratedFDerivWithin ℝ b (expSep s ∘ Real.log) (Ioi 0) y‖ ≤
      24 * (3 * (1 + ‖s‖) ^ i) * D ^ 4 := by
    intro b hb
    have := norm_iteratedFDerivWithin_comp_le (g := expSep s) (f := Real.log) (n := b) (N := ∞)
      (contDiff_expSep s).contDiffOn hlog (by exact_mod_cast le_top) uniqueDiffOn_univ hUd
      (mapsTo_univ _ _) hy0 (C := 3 * (1 + ‖s‖) ^ i) (D := D)
      (fun j hj ↦ hE j (hj.trans hb))
      (fun j hj1 hjb ↦ hKD j hj1 (by omega) y hyI)
    refine this.trans ?_
    have hfac : (b.factorial : ℝ) ≤ 24 := by
      have : b.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le (by omega)
      exact_mod_cast this.trans (by decide)
    have hDb : D ^ b ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by omega)
    have h3 : 0 ≤ 3 * (1 + ‖s‖) ^ i := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hfac h3) hDb (by positivity) (by positivity)
  -- Leibniz on `Ioi 0`
  have hprod : psiSep ω₀ s = fun y ↦ (ofRealCLM ∘ ω₀) y * (expSep s ∘ Real.log) y := rfl
  have hwithin := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := psiSep ω₀ s) i hU hy0
  rw [← hwithin, hprod]
  refine (norm_iteratedFDerivWithin_mul_le (ofRealCLM.contDiff.comp hω₀).contDiffOn
    ((contDiff_expSep s).comp_contDiffOn hlog) hUd hy0 (by exact_mod_cast le_top)).trans ?_
  have hω' : ∀ a ≤ i, ‖iteratedFDerivWithin ℝ a (ofRealCLM ∘ ω₀) (Ioi 0) y‖ ≤ Cω := by
    intro a ha
    rw [iteratedFDerivWithin_of_isOpen a hU hy0]
    exact hCω a (by omega) y
  have hs1 : (1 + ‖s‖) ^ i ≤ (1 + ‖s‖) ^ 4 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg s]) hi
  calc ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
        ‖iteratedFDerivWithin ℝ a (ofRealCLM ∘ ω₀) (Ioi 0) y‖ *
        ‖iteratedFDerivWithin ℝ (i - a) (expSep s ∘ Real.log) (Ioi 0) y‖
      ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * Cω * (24 * (3 * (1 + ‖s‖) ^ i) * D ^ 4) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        gcongr
        · exact hω' a ha'
        · exact hcomp _ (Nat.sub_le _ _)
    _ = (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) * Cω * (24 * 3 * D ^ 4) * (1 + ‖s‖) ^ i := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ ≤ 16 * Cω * (24 * 3 * D ^ 4) * (1 + ‖s‖) ^ 4 := by
        have hsum : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = 2 ^ i := by
          exact_mod_cast Nat.sum_range_choose i
        rw [hsum]
        have h2 : (2 : ℝ) ^ i ≤ 16 := by
          calc (2 : ℝ) ^ i ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hi
            _ = 16 := by norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCω0)
          (by positivity)) hs1 (by positivity) (by positivity)
