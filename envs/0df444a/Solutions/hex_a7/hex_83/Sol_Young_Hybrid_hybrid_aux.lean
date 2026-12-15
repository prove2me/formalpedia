-- Prove2me | solution 1 for Young.Hybrid.hybrid_aux
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:44:57.639568+00:00
-- url     : https://prove2.me/submissions/929321c5-b6e6-4ed4-8ef2-42cc973d1c00

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Theorems.hex_eb.hex_15.Thm_Young_Hybrid_famSum_const_mul
import Theorems.hex_15.hex_32.Thm_Young_Hybrid_famSum_mono
import Theorems.hex_95.hex_ea.Thm_Young_Hybrid_integrable_kernel_expSum
import Theorems.hex_2d.hex_91.Thm_Young_Hybrid_integrable_normSq_gaussSum_prime
import Theorems.hex_49.hex_15.Thm_Young_Hybrid_integral_famSum
import Theorems.hex_91.hex_51.Thm_Young_Hybrid_intervalIntegral_le_kernel
import Theorems.hex_d7.hex_80.Thm_Young_Hybrid_kernel_identity
import Theorems.hex_f6.hex_69.Thm_Young_Hybrid_natCast_cpow_eq
import Theorems.hex_fb.hex_6b.Thm_Young_Hybrid_pointwise_bound
import Mathlib

/-!
# The hybrid large sieve for the family `χθ`

`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt
   ≪ (1 + log T) (Q²kT + N) ∑ |c_n|²`

(`hybridLargeSieve`). The proof: the Gaussian form of Gallagher's lemma (`kernel_identity`) turns the
`t`-integral into an `x`-integral of sums `∑_n c_n χθ(n) e^{−a(x − log n)²}`; for each `x` the terms
with `|x − log n| ≤ h` lie in an interval of length `≪ hN` and get the large sieve for the family
(`largeSieve_family`) with that length, and the others are damped by `e^{−a h²}`.
-/

open Finset ElliottHalberstam MeasureTheory

namespace Young.Hybrid

/-! ### Sums over the family -/



variable {Q k : ℕ}



theorem famSum_nonneg {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (h : ∀ q χ θ, 0 ≤ f q χ θ) : 0 ≤ famSum Q k f := by
  unfold famSum
  refine sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (sum_nonneg fun χ _ ↦
    sum_nonneg fun θ _ ↦ h q χ θ)









/-! ### The large sieve for coefficients supported in an interval -/



/-! ### The pointwise bound in `x` -/













/-! ### Integrating over `x` -/



theorem gw_sq (a x : ℝ) (n : ℕ) :
    gw a x n ^ 2 = Real.exp (-(2 * a) * (x - Real.log n) ^ 2) := by
  unfold gw; rw [sq, ← Real.exp_add]; congr 1; ring

theorem integrable_gw {a : ℝ} (ha : 0 < a) (n : ℕ) : Integrable (fun x ↦ gw a x n) :=
  (integrable_exp_neg_mul_sq ha).comp_sub_right (Real.log n)

theorem integral_gw {a : ℝ} (n : ℕ) : ∫ x, gw a x n = Real.sqrt (Real.pi / a) := by
  unfold gw
  rw [integral_sub_right_eq_self (fun y ↦ Real.exp (-a * y ^ 2)) (Real.log n), integral_gaussian]

theorem integrable_gw_sq {a : ℝ} (ha : 0 < a) (n : ℕ) : Integrable (fun x ↦ gw a x n ^ 2) := by
  simp_rw [gw_sq]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)).comp_sub_right (Real.log n)

theorem integral_gw_sq (a : ℝ) (n : ℕ) : ∫ x, gw a x n ^ 2 = Real.sqrt (Real.pi / (2 * a)) := by
  simp_rw [gw_sq]
  rw [integral_sub_right_eq_self (fun y ↦ Real.exp (-(2 * a) * y ^ 2)) (Real.log n),
    integral_gaussian]





/-! ### The hybrid large sieve -/



end Young.Hybrid



open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

/-- The hybrid large sieve with free parameters `T' ≥ 2T` (kernel width) and `h ≥ 0`
(near/far cut). -/
theorem solution (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {T T' h : ℝ} (hT : 0 ≤ T)
    (hTT : 2 * T ≤ T') (hT' : 0 < T') (hh : 0 ≤ h) :
    famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) +
        Real.sqrt 2 * (2 * (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4)) *
          Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  set a : ℝ := T' ^ 2 / (2 * Real.pi) with ha_def
  have ha : 0 < a := by positivity
  set A : ℝ := 2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) with hA
  set B : ℝ := 2 * (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * Real.exp (-a * h ^ 2) with hB
  have hE : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * h); linarith
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set d : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℕ → ℂ :=
    fun q χ θ n ↦ c n * χ n * θ n with hd
  have hS : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ),
      ∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I) =
        expSum (Icc 1 N) (d q χ θ) (fun n ↦ Real.log n) t := by
    intro q χ θ t
    unfold expSum
    refine sum_congr rfl fun n hn ↦ ?_
    rw [natCast_cpow_eq (mem_Icc.1 hn).1]
  have hG : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (x : ℝ),
      gaussSum' (Icc 1 N) (d q χ θ) (fun n ↦ Real.log n) a x =
        ∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ) := fun _ _ _ _ ↦ rfl
  have step1 : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k),
      ∫ t in -T..T, ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        3 * (T' ^ 2 / Real.pi) *
          ∫ x, ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2 := by
    intro q χ θ
    simp_rw [hS]
    have hcont : Continuous (expSum (Icc 1 N) (d q χ θ) (fun n ↦ Real.log n)) := by
      unfold expSum; fun_prop
    refine (intervalIntegral_le_kernel hT hTT hT' _ hcont
      (integrable_kernel_expSum _ _ _ hT')).trans (le_of_eq ?_)
    rw [kernel_identity _ _ _ hT', mul_assoc]
    rfl
  have hint : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k),
      Integrable (fun x ↦ ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) := by
    intro q χ θ
    simp_rw [← hG]
    exact integrable_normSq_gaussSum_prime _ _ _ ha
  have hterm : ∀ n, Integrable (fun x ↦ ‖c n‖ ^ 2 * (A * gw a x n ^ 2 + B * gw a x n)) :=
    fun n ↦ (((integrable_gw_sq ha n).const_mul A).add
      ((integrable_gw ha n).const_mul B)).const_mul _
  have hRint : Integrable (fun x ↦ ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 *
      (A * gw a x n ^ 2 + B * gw a x n)) :=
    integrable_finsetSum _ fun n _ ↦ hterm n
  have hR : ∫ x, ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (A * gw a x n ^ 2 + B * gw a x n) =
      ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 *
        (A * Real.sqrt (Real.pi / (2 * a)) + B * Real.sqrt (Real.pi / a)) := by
    rw [integral_finsetSum _ fun n _ ↦ hterm n]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_add ((integrable_gw_sq ha n).const_mul A)
      ((integrable_gw ha n).const_mul B), integral_const_mul, integral_const_mul,
      integral_gw_sq, integral_gw]
  have hs1 : Real.sqrt (Real.pi / (2 * a)) = Real.pi / T' := by
    rw [show Real.pi / (2 * a) = (Real.pi / T') ^ 2 by rw [ha_def]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have hs2 : Real.sqrt (Real.pi / a) = Real.sqrt 2 * (Real.pi / T') := by
    rw [show Real.pi / a = 2 * (Real.pi / T') ^ 2 by rw [ha_def]; field_simp,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  calc famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2)
      ≤ famSum Q k (fun q χ θ ↦ 3 * (T' ^ 2 / Real.pi) *
          ∫ x, ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) := famSum_mono step1
    _ = 3 * (T' ^ 2 / Real.pi) * ∫ x, famSum Q k (fun q χ θ ↦
          ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) := by
        rw [famSum_const_mul, integral_famSum hint]
    _ ≤ 3 * (T' ^ 2 / Real.pi) *
          ∫ x, ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (A * gw a x n ^ 2 + B * gw a x n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦
          famSum_nonneg fun _ _ _ ↦ sq_nonneg _) hRint (Filter.Eventually.of_forall fun x ↦ ?_)
        refine (pointwise_bound hQ hk N c ha.le hh x).trans (le_of_eq ?_)
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hA, hB]
    _ = _ := by
        rw [hR, hs1, hs2, mul_sum, mul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hA, hB]
        field_simp
