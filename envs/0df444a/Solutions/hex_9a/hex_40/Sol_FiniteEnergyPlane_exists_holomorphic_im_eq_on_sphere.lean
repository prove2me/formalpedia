-- Prove2me | solution 1 for FiniteEnergyPlane.exists_holomorphic_im_eq_on_sphere
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T15:04:59.835339+00:00
-- url     : https://prove2.me/submissions/0ef9c236-be0d-40d6-a5b8-f0b62b6fd770

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Theorems.hex_0f.hex_25.Thm_FiniteEnergyPlane_contDiffOn_closedBall_tsum_mul_pow
import Theorems.hex_ef.hex_a3.Thm_FiniteEnergyPlane_norm_fourierCoeffOn_mul_pow_le
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries



/-! Child X2 of `disk_dbar_exists_interpolating_pow`: holomorphic functions on the disk, smooth up
to the boundary, with prescribed imaginary part on the unit circle. -/
namespace FiniteEnergyPlane

open Metric Filter Topology Set ComplexConjugate
open scoped ContDiff Real

lemma summable_norm_of_rapid_aux {a : ℕ → ℂ} (ha : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * (n : ℝ) ^ m ≤ C) :
    Summable fun n => ‖a n‖ := by
  obtain ⟨C, hC⟩ := ha 2
  obtain ⟨C0, hC0⟩ := ha 0
  have hs : Summable fun n : ℕ => (max C C0) * (1 / ((n : ℝ) + 1) ^ 2) * 4 := by
    apply Summable.mul_right
    apply Summable.mul_left
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : ‖a 0‖ ≤ max C C0 := le_trans (by simpa using hC0 0) (le_max_right _ _)
    norm_num
    nlinarith [norm_nonneg (a 0)]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := hC n
    have hpos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hle : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos]
    calc ‖a n‖ * ((n : ℝ) + 1) ^ 2 ≤ ‖a n‖ * (4 * (n : ℝ) ^ 2) := by gcongr
      _ = 4 * (‖a n‖ * (n : ℝ) ^ 2) := by ring
      _ ≤ 4 * max C C0 := by nlinarith [le_max_left C C0]
      _ = max C C0 * 4 := by ring

theorem exists_holomorphic_im_eq_on_sphere_aux (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H (closedBall 0 1) ∧ DifferentiableOn ℂ H (ball 0 1) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (H ζ).im = ψ ζ := by
  haveI : Fact (0 < (1 : ℝ) - 0) := ⟨by norm_num⟩
  let e : ℝ → ℂ := fun t => Complex.exp (2 * π * Complex.I * t)
  let γ : ℝ → ℂ := fun t => (ψ (e t) : ℂ)
  have he : ContDiff ℝ ∞ e := by
    apply Complex.contDiff_exp.comp
    exact contDiff_const.mul Complex.ofRealCLM.contDiff
  have hγ : ContDiff ℝ ∞ γ := Complex.ofRealCLM.contDiff.comp (hψ.comp he)
  have hper : Function.Periodic γ 1 := by
    intro t
    have : e (t + 1) = e t := by
      simp only [e]; push_cast
      rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]
    simp [γ, this]
  -- the continuous function on the circle
  let f : C(AddCircle ((1 : ℝ) - 0), ℂ) :=
    ⟨fun x => (ψ ((AddCircle.toCircle x : Circle) : ℂ) : ℂ),
      Complex.continuous_ofReal.comp (hψ.continuous.comp
        (continuous_subtype_val.comp AddCircle.continuous_toCircle))⟩
  have hf_coe : ∀ t : ℝ, f (t : AddCircle ((1 : ℝ) - 0)) = γ t := by
    intro t
    simp only [f, ContinuousMap.coe_mk, γ, e, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 3; push_cast; ring
  have hf_lift : (f : AddCircle ((1 : ℝ) - 0) → ℂ) = AddCircle.liftIoc ((1 : ℝ) - 0) 0 γ := by
    funext x
    rw [← AddCircle.coe_equivIoc (p := (1 : ℝ) - 0) (a := 0) (y := x), hf_coe]
    simp [AddCircle.liftIoc]
  let c : ℤ → ℂ := fourierCoeff f
  have hc : ∀ n, c n = fourierCoeffOn zero_lt_one γ n := by
    intro n; simp only [c, fourierCoeffOn, hf_lift]
  have hcd : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℤ, ‖c n‖ * |(n : ℝ)| ^ m ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := norm_fourierCoeffOn_mul_pow_le γ hγ hper m
    exact ⟨C, fun n => by rw [hc]; exact hC n⟩
  -- the coefficients
  let a : ℕ → ℂ := fun n => if n = 0 then c 0 else c n + conj (c (-(n : ℤ)))
  have had : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * (n : ℝ) ^ m ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := hcd m
    refine ⟨2 * C, fun n => ?_⟩
    have h1 := hC n
    have h2 := hC (-(n : ℤ))
    simp only [Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast] at h1 h2
    have hC0 : 0 ≤ C := le_trans (by positivity) h1
    by_cases hn : n = 0
    · subst hn
      have h1' : ‖c 0‖ * ((0 : ℕ) : ℝ) ^ m ≤ C := by simpa using h1
      simp only [a, if_true]
      linarith
    · simp only [a, hn, if_false]
      calc ‖c n + conj (c (-(n : ℤ)))‖ * (n : ℝ) ^ m
          ≤ (‖c n‖ + ‖c (-(n : ℤ))‖) * (n : ℝ) ^ m := by
            gcongr; exact le_trans (norm_add_le _ _) (by rw [RCLike.norm_conj])
        _ ≤ 2 * C := by nlinarith
  obtain ⟨hHc, hHd⟩ := contDiffOn_closedBall_tsum_mul_pow a had
  have hsa : Summable fun n => ‖a n‖ := summable_norm_of_rapid_aux had
  refine ⟨fun z => Complex.I * ∑' n, a n * z ^ n, contDiffOn_const.mul hHc,
    (differentiableOn_const _).mul hHd, ?_⟩
  intro ζ hζ
  have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
  -- an angle for ζ
  obtain ⟨t, het⟩ : ∃ t : ℝ, e t = ζ := by
    refine ⟨Complex.arg ζ / (2 * π), ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ1] at this
    simp only [Complex.ofReal_one, one_mul] at this
    conv_rhs => rw [← this]
    simp only [e]; congr 1; push_cast; field_simp
  -- summability of c over ℤ
  have hsc : Summable c := by
    have hn : ∀ s : ℤ → ℤ, (∀ n : ℕ, |((s n : ℤ) : ℝ)| = n) →
        Summable fun n : ℕ => ‖c (s n)‖ := by
      intro s hs
      apply summable_norm_of_rapid_aux (a := fun n => c (s n))
      intro m
      obtain ⟨C, hC⟩ := hcd m
      exact ⟨C, fun n => by have := hC (s n); rwa [hs n] at this⟩
    have h1 : Summable fun n : ℕ => ‖c (n : ℤ)‖ := hn (fun n => (n : ℤ)) (fun n => by simp)
    have h2 : Summable fun n : ℕ => ‖c (-(n : ℤ))‖ := hn (fun n => -(n : ℤ)) (fun n => by simp)
    exact (Summable.of_nat_of_neg (f := fun n : ℤ => ‖c n‖) h1 h2).of_norm
  have hS := has_pointwise_sum_fourier_series_of_summable hsc (t : AddCircle ((1 : ℝ) - 0))
  rw [hf_coe] at hS
  have hfour : ∀ n : ℕ, (fourier (n : ℤ) (t : AddCircle ((1 : ℝ) - 0)) : ℂ) = ζ ^ n := by
    intro n
    rw [fourier_coe_apply]
    conv_rhs => rw [← het]
    simp only [e]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hfourn : ∀ n : ℕ, (fourier (-(n : ℤ)) (t : AddCircle ((1 : ℝ) - 0)) : ℂ) = conj (ζ ^ n) := by
    intro n; rw [fourier_neg, hfour]
  have hS2 := hS.nat_add_neg
  have hre1 := Complex.reCLM.hasSum hS2
  have hre2 := hre1.sub (hasSum_ite_eq 0 (c 0).re)
  have hA : HasSum (fun n => (a n * ζ ^ n).re) (∑' n, a n * ζ ^ n).re := by
    have h0 : HasSum (fun n => a n * ζ ^ n) (∑' n, a n * ζ ^ n) := by
      refine (Summable.of_norm_bounded hsa fun n => ?_).hasSum
      rw [norm_mul, norm_pow, hζ1, one_pow, mul_one]
    exact Complex.reCLM.hasSum h0
  have heq : (fun n => (a n * ζ ^ n).re) = fun n : ℕ =>
      Complex.reCLM (c (n : ℤ) • fourier (n : ℤ) (t : AddCircle ((1 : ℝ) - 0)) +
        c (-(n : ℤ)) • fourier (-(n : ℤ)) (t : AddCircle ((1 : ℝ) - 0))) -
        (if n = 0 then (c 0).re else 0) := by
    funext n
    simp only [Complex.reCLM_apply, smul_eq_mul, hfour, hfourn, Complex.add_re]
    by_cases hn : n = 0
    · subst hn; simp [a, Complex.mul_re]
    · simp only [a, hn, if_false, sub_zero, add_mul, Complex.add_re]
      congr 1
      rw [← Complex.conj_re (c _ * conj (ζ ^ n)), map_mul, Complex.conj_conj]
  rw [heq] at hA
  have huniq := hA.unique hre2
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]
  rw [huniq]
  simp only [Complex.reCLM_apply, Complex.add_re, Int.cast_zero, neg_zero, fourier_zero,
    smul_eq_mul, mul_one, Complex.ofReal_re]
  show (ψ (e t) : ℂ).re + (c 0).re - (c 0).re = ψ ζ
  rw [het, Complex.ofReal_re]; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H (closedBall 0 1) ∧ DifferentiableOn ℂ H (ball 0 1) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (H ζ).im = ψ ζ :=
  exists_holomorphic_im_eq_on_sphere_aux ψ hψ
