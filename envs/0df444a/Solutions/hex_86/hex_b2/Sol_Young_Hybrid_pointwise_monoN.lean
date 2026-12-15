-- Prove2me | solution 1 for Young.Hybrid.pointwise_monoN
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:36.881105+00:00
-- url     : https://prove2.me/submissions/23088e2d-e7d6-4a35-90f3-c79c2685b373

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_84.hex_f2.Thm_Young_Hybrid_card_primes_dvd_mul_log_le
import Theorems.hex_e5.hex_d8.Thm_Young_Hybrid_mem_moduli
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_27.hex_57.Thm_Young_Hybrid_norm_add_sq_le_prime
import Theorems.hex_b4.hex_f5.Thm_Young_Hybrid_norm_char_eq_one
import Theorems.hex_c5.hex_2d.Thm_Young_Hybrid_norm_eit
import Theorems.hex_b0.hex_79.Thm_Young_Hybrid_sum_liftCoeff_prime
import Mathlib

/-!
# Monotonicity of `Δ` in `N` (Young's Lemma 2.1)

If `Ps` is a set of primes `p ≥ P`, none dividing `k`, with `|Ps| log P ≥ 2 (log Q + 2 log N)`, and
`Δ(Q, k, T, Np) ≤ D` for every `p ∈ Ps`, then `Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime`).

The proof is Young's (after Forti–Viola and Heath-Brown): average over `p ∈ Ps`; the moduli `q`
divisible by `p` and the pairs with `p ∣ ab` are rare and cost at most `Δ(Q, k, T, N)/2`; for the
others, `(a, b) ↦ (pa, b)` maps the pairs of size `N` to pairs of size `Np`, and
`λ(pa, b) = ψ(p) p^{it} λ(a, b)` with `|ψ(p) p^{it}| = 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-! ### Counting prime divisors -/



/-! ### Multiplying `a` by a prime -/



theorem lam_mul_left {q k : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ)
    {p a b : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) :
    lam χ θ t (p * a, b) = (χ p * θ p * eit t p) * lam χ θ t (a, b) := by
  unfold lam eit
  have hlog : Real.log ((p * a : ℕ) : ℝ) = Real.log p + Real.log a := by
    push_cast
    exact Real.log_mul (by positivity) (by positivity)
  simp only
  rw [hlog]
  have : Complex.exp ((t * (Real.log p + Real.log a - Real.log b) : ℝ) * Complex.I) =
      Complex.exp ((t * Real.log p : ℝ) * Complex.I) *
        Complex.exp ((t * (Real.log a - Real.log b) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]
  push_cast
  simp only [map_mul]
  ring

theorem lamΘ_mul_left (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (t : ℝ) {p a b : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) :
    lamΘ Θ χ θ t (p * a, b) = (χ p * θ p * eit t p) * lamΘ Θ χ θ t (a, b) := by
  classical
  unfold lamΘ
  split_ifs
  · exact lam_mul_left χ θ t hp ha
  · simp







theorem sum_liftCoeff {N : ℝ} {p : ℕ} (hp : p.Prime) (γ : ℕ × ℕ → ℂ) (f : ℕ × ℕ → ℂ) :
    ∑ y ∈ pairs (N * p), liftCoeff N p γ y * f y =
      ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), γ x * f (p * x.1, x.2) :=
  sum_liftCoeff_prime hp γ (fun z y ↦ z * f y) (fun y ↦ zero_mul _)



/-! ### The argument -/



variable {Θ : ThetaSel}





















end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

open scoped Classical in
/-- The pointwise inequality behind Lemma 2.1. -/
theorem solution {Q N P : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hP : 1 < P) (Ps : Finset ℕ)
    (hprime : ∀ p ∈ Ps, p.Prime) (hpk : ∀ p ∈ Ps, ¬ p ∣ k) (hpP : ∀ p ∈ Ps, P ≤ p)
    (γ : ℕ × ℕ → ℂ) (t : ℝ) :
    (Ps.card : ℝ) * famG Θ Q k N γ t ≤ Real.log Q / Real.log P * famG Θ Q k N γ t +
      ∑ p ∈ Ps, (2 * famG Θ Q k (N * p) (liftCoeff N p γ) t + 2 * famG Θ Q k N (divCoeff p γ) t) := by
  have hlogP : 0 < Real.log P := Real.log_pos hP
  set Y : ℕ → ℝ := fun q ↦ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖∑ x ∈ pairs N, γ x * lamΘ Θ χ θ t x‖ ^ 2 with hY
  have hY0 : ∀ q, 0 ≤ Y q := fun q ↦ by simp only [hY]; positivity
  have hG : famG Θ Q k N γ t = ∑ q ∈ moduli Q k, Y q := rfl
  -- split the moduli according to `p ∣ q`
  have hsplit : (Ps.card : ℝ) * famG Θ Q k N γ t =
      ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q +
        ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ ¬ p ∣ q), Y q := by
    rw [← sum_add_distrib, hG, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun p _ ↦ (sum_filter_add_sum_filter_not _ _ _).symm
  -- the moduli divisible by some `p ∈ Ps`
  have partA : ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q ≤
      Real.log Q / Real.log P * famG Θ Q k N γ t := by
    rw [hG, mul_sum]
    calc ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q
        = ∑ q ∈ moduli Q k, ((Ps.filter (· ∣ q)).card : ℝ) * Y q := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun q _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ moduli Q k, Real.log Q / Real.log P * Y q := by
          refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (hY0 q)
          obtain ⟨hq1, hqQ, -, -⟩ := mem_moduli hq
          rw [le_div_iff₀ hlogP]
          exact (card_primes_dvd_mul_log_le Ps hprime hP hpP hq1).trans
            (Real.log_le_log (by exact_mod_cast hq1) hqQ)
  -- the other moduli
  have partB : ∀ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ ¬ p ∣ q), Y q ≤
      2 * famG Θ Q k (N * p) (liftCoeff N p γ) t + 2 * famG Θ Q k N (divCoeff p γ) t := by
    intro p hp
    have hpp := hprime p hp
    unfold famG
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine (sum_le_sum fun q hq ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ ↦ by positivity)
    rw [mem_filter] at hq
    have hpq : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hpp).2 hq.2
    have hpk' : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hpp).2 (hpk p hp)
    simp only [hY]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun χ _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun θ _ ↦ ?_
    have hc : ‖χ p * θ p * eit t p‖ = 1 := by
      rw [norm_mul, norm_mul, norm_char_eq_one χ hpq, norm_char_eq_one θ hpk', norm_eit]; ring
    have e1 : ∑ x ∈ pairs N, γ x * lamΘ Θ χ θ t x =
        ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), γ x * lamΘ Θ χ θ t x +
          ∑ x ∈ pairs N, divCoeff p γ x * lamΘ Θ χ θ t x := by
      rw [← sum_filter_add_sum_filter_not (pairs N) (fun x ↦ ¬ p ∣ x.1 * x.2)]
      congr 1
      simp only [not_not, divCoeff]
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    have e2 : ∑ y ∈ pairs (N * p), liftCoeff N p γ y * lamΘ Θ χ θ t y =
        (χ p * θ p * eit t p) *
          ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), γ x * lamΘ Θ χ θ t x := by
      rw [sum_liftCoeff hpp, mul_sum]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [lamΘ_mul_left Θ χ θ t hpp.one_lt.le (mem_pairs (mem_filter.1 hx).1).1]
      ring
    have e3 : ‖∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), γ x * lamΘ Θ χ θ t x‖ =
        ‖∑ y ∈ pairs (N * p), liftCoeff N p γ y * lamΘ Θ χ θ t y‖ := by
      rw [e2, norm_mul, hc, one_mul]
    rw [e1]
    refine (norm_add_sq_le_prime _ _).trans (le_of_eq ?_)
    rw [e3]
  rw [hsplit]
  have := sum_le_sum partB
  linarith
