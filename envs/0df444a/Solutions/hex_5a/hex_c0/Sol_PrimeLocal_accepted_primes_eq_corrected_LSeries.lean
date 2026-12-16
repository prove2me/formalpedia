-- Prove2me | solution 1 for PrimeLocal.accepted_primes_eq_corrected_LSeries
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:40:25.915662+00:00
-- url     : https://prove2.me/submissions/f2e28c86-9fed-45eb-92a0-43a93e78d36a

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
set_option autoImplicit false
open Complex ArithmeticFunction
open scoped ArithmeticFunction

theorem solution {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) =
      LSeries (fun n => if n.Coprime 30 then (Λ n : ℂ) else 0) s := by

  let f : ℕ → ℂ := fun n => if n.Coprime 30 then (Λ n : ℂ) else 0
  have hsum : Summable (LSeries.term f s) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    rw [LSeriesSummable, ← summable_norm_iff] at h
    rw [← summable_norm_iff]
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => LSeries.norm_term_le s ?_)
    dsimp [f]
    split_ifs
    · exact le_rfl
    · exact (norm_zero).le.trans (norm_nonneg _)
  have hsupp : Function.support (LSeries.term f s) ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    have hz : Λ n = 0 := vonMangoldt_eq_zero_iff.mpr h
    exact hn (by simp [LSeries.term, f, hz])
  change _ = ∑' n, LSeries.term f s n
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hsum hsupp]
  refine tsum_congr (fun p => ?_)
  have hc : (p : ℕ).Coprime 30 ↔ 5 < (p : ℕ) := by
    have hp := p.prop
    by_cases hg : 5 < (p : ℕ)
    · refine iff_of_true ?_ hg
      rw [hp.coprime_iff_not_dvd]
      intro h
      rw [show 30 = (2 : ℕ) * 3 * 5 from rfl] at h
      rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact (not_le_of_gt (show 2 < (p : ℕ) by omega)) (Nat.le_of_dvd (by decide) h)
        · exact (not_le_of_gt (show 3 < (p : ℕ) by omega)) (Nat.le_of_dvd (by decide) h)
      · exact (not_le_of_gt hg) (Nat.le_of_dvd (by decide) h)
    · have hb : (p : ℕ) ≤ 5 := le_of_not_gt hg
      generalize (p : ℕ) = m at hp hb ⊢
      interval_cases m <;> first | decide | exact absurd hp (by decide)
  have he (k : ℕ) :
      LSeries.term f s ((p : ℕ) ^ (k + 1)) =
      if 5 < (p : ℕ) then (p : ℂ).log * (((p : ℂ) ^ s)⁻¹) ^ (k + 1) else 0 := by
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero)]
    simp only [f, Nat.coprime_pow_left_iff (Nat.succ_pos k), hc,
      vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.prop,
      Complex.natCast_log, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      Complex.cpow_nat_mul, div_eq_mul_inv, inv_pow]
    split <;> simp
  rw [tsum_congr he]
  by_cases hp : 5 < (p : ℕ)
  · simp only [if_pos hp, pow_succ' _ ( _ : ℕ), ← mul_assoc]
    let z : ℂ := (p : ℂ) ^ s
    have hz : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr p.prop.ne_zero))
    have hg : ‖z⁻¹‖ < 1 := by
      dsimp [z]
      rw [← Complex.cpow_neg]
      exact (Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num)
    have hsub : z * (1 - z⁻¹) = z - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hz]
    change (p : ℂ).log / (z - 1) = ∑' k : ℕ, (p : ℂ).log * z⁻¹ * (z⁻¹) ^ k
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hg, ← hsub, div_eq_mul_inv, mul_inv, mul_assoc]
  · simp [hp]
