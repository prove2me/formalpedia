-- Prove2me | solution 1 for Erdos4Analytic.indexed_pnt
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T21:47:08.402683+00:00
-- url     : https://prove2.me/submissions/c79eb416-6eb0-4d2c-8f39-e2e8f55c8418

import Mathlib
import Theorems.hex_d0.hex_d0.Thm_prime_number_theorem_gap

set_option autoImplicit false

open Filter Asymptotics Topology Real

namespace Erdos4Analytic

/-- The real prime-counting function used by `prime_number_theorem_gap`. -/
noncomputable def realPrimeCount (x : ℝ) : ℝ :=
  ∑ _p ∈ (Finset.range (Nat.floor x)).filter Nat.Prime, (1 : ℝ)

/-- The limit form of the prime number theorem is an asymptotic equivalence. -/
theorem realPrimeCount_isEquivalent_of_tendsto
    (h : Tendsto (fun x : ℝ => realPrimeCount x / (x / log x)) atTop (𝓝 1)) :
    realPrimeCount ~[atTop] (fun x : ℝ => x / log x) := by
  apply (isEquivalent_iff_tendsto_one ?_).2 h
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (div_pos (by linarith) (Real.log_pos hx)).ne'

@[simp] theorem realPrimeCount_eq_primeCounting'_floor (x : ℝ) :
    realPrimeCount x = (Nat.primeCounting' ⌊x⌋₊ : ℝ) := by
  simp [realPrimeCount, Nat.primeCounting', Nat.count_eq_card_filter_range]

@[simp] theorem realPrimeCount_natCast (n : ℕ) :
    realPrimeCount (n : ℝ) = (Nat.primeCounting' n : ℝ) := by
  simp

@[simp] theorem realPrimeCount_nth_prime (n : ℕ) :
    realPrimeCount (n.nth Nat.Prime : ℝ) = (n : ℝ) := by
  rw [realPrimeCount_natCast, Nat.primeCounting'_nth_eq]

/-- The logarithm of `2*n*log n` is asymptotic to `log n`. -/
theorem log_two_mul_natCast_mul_log_isEquivalent :
    (fun n : ℕ => log (2 * ((n : ℝ) * log (n : ℝ)))) ~[atTop]
      (fun n : ℕ => log (n : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hprod : Tendsto (fun n : ℕ => (n : ℝ) * log (n : ℝ)) atTop atTop :=
    hn.atTop_mul_atTop₀ hlogn
  have hlittle : (fun n : ℕ => log (log (n : ℝ))) =o[atTop]
      (fun n : ℕ => log (n : ℝ)) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.comp_tendsto hlogn
  have hprodlog : (fun n : ℕ => log ((n : ℝ) * log (n : ℝ))) ~[atTop]
      (fun n : ℕ => log (n : ℝ)) := by
    apply (Asymptotics.IsEquivalent.refl.add_isLittleO hlittle).congr_left
    filter_upwards [hn.eventually_gt_atTop 0, hlogn.eventually_gt_atTop 0] with n hn' hlogn'
    exact (Real.log_mul hn'.ne' hlogn'.ne').symm
  have hconst : (fun n : ℕ => log 2 + log ((n : ℝ) * log (n : ℝ))) ~[atTop]
      (fun n : ℕ => log (n : ℝ)) :=
    hprodlog.const_add_of_norm_tendsto_atTop (c := log 2)
      (tendsto_norm_atTop_atTop.comp hlogn)
  apply hconst.congr_left
  filter_upwards [hn.eventually_gt_atTop 0, hlogn.eventually_gt_atTop 0] with n hn' hlogn'
  exact (Real.log_mul (by norm_num) (mul_ne_zero hn'.ne' hlogn'.ne')).symm

/-- Inversion of the real prime-counting PNT at the enumerated primes.
The only analytic input is the displayed real-variable equivalence. -/
theorem indexed_pnt_of_realPrimeCount_isEquivalent
    (hpi : realPrimeCount ~[atTop] (fun x : ℝ => x / log x)) :
    (fun n : ℕ => (n.nth Nat.Prime : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * log (n : ℝ)) := by
  let p : ℕ → ℝ := fun n => (n.nth Nat.Prime : ℝ)
  let y : ℕ → ℝ := fun n => 2 * ((n : ℝ) * log (n : ℝ))
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hp : Tendsto p atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hy : Tendsto y atTop atTop := by
    exact (hn.atTop_mul_atTop₀ hlogn).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hlogy : (fun n => log (y n)) ~[atTop] (fun n : ℕ => log (n : ℝ)) := by
    simpa only [y] using log_two_mul_natCast_mul_log_isEquivalent
  have hpin : realPrimeCount ∘ p ~[atTop] (fun n => p n / log (p n)) := by
    simpa only [Function.comp_def] using hpi.comp_tendsto hp
  have hn_equiv : (fun n : ℕ => (n : ℝ)) ~[atTop] (fun n => p n / log (p n)) := by
    apply hpin.congr_left
    filter_upwards with n
    exact realPrimeCount_nth_prime n
  have hmain : p ~[atTop] (fun n : ℕ => (n : ℝ) * log (p n)) := by
    have hmul := hn_equiv.symm.mul
      (Asymptotics.IsEquivalent.refl (l := atTop) (u := fun n => log (p n)))
    apply hmul.congr_left
    filter_upwards [(Real.tendsto_log_atTop.comp hp).eventually_gt_atTop 0] with n hlogp
    exact div_mul_cancel₀ (p n) hlogp.ne'
  have hpy : realPrimeCount ∘ y ~[atTop] (fun n => y n / log (y n)) := by
    simpa only [Function.comp_def] using hpi.comp_tendsto hy
  have hdiv : (fun n => y n / log (y n)) ~[atTop] (fun n : ℕ => 2 * (n : ℝ)) := by
    have h := (Asymptotics.IsEquivalent.refl (l := atTop) (u := y)).div hlogy
    apply h.congr_right
    filter_upwards [hlogn.eventually_gt_atTop 0] with n hlogn'
    change 2 * ((n : ℝ) * log (n : ℝ)) / log (n : ℝ) = 2 * (n : ℝ)
    field_simp [hlogn'.ne']
  have hycount : realPrimeCount ∘ y ~[atTop] (fun n : ℕ => 2 * (n : ℝ)) := hpy.trans hdiv
  have hb := hycount.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlarge_count : ∀ᶠ n : ℕ in atTop, (n : ℝ) < realPrimeCount (y n) := by
    filter_upwards [hb, eventually_gt_atTop 0] with n hnb hn
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hnb' : |realPrimeCount (y n) - 2 * (n : ℝ)| ≤
        (1 / 4 : ℝ) * |2 * (n : ℝ)| := by
      simpa only [Pi.sub_apply, Function.comp_def, Real.norm_eq_abs] using hnb
    have hlow := (abs_le.mp hnb').1
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))] at hlow
    linarith
  have hupper : ∀ᶠ n : ℕ in atTop, p n < y n := by
    filter_upwards [hlarge_count, eventually_ge_atTop 1] with n hn hn1
    have hcnt : n < Nat.primeCounting' ⌊y n⌋₊ := by
      have hr : (n : ℝ) < (Nat.primeCounting' ⌊y n⌋₊ : ℝ) := by
        simpa only [realPrimeCount_eq_primeCounting'_floor] using hn
      exact_mod_cast hr
    change n < Nat.count Nat.Prime ⌊y n⌋₊ at hcnt
    have hlt : n.nth Nat.Prime < ⌊y n⌋₊ :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1 hcnt
    have hr : p n < (⌊y n⌋₊ : ℝ) := by
      dsimp only [p]
      exact_mod_cast hlt
    have hy0 : 0 ≤ y n := by
      have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      dsimp only [y]
      positivity [Real.log_nonneg hnreal]
    exact hr.trans_le (Nat.floor_le hy0)
  have hlogO : (fun n => log (p n) - log (n : ℝ)) =O[atTop]
      (fun n => log (y n) - log (n : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [hupper, eventually_ge_atTop 1] with n hpu hn1
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hpge : (n : ℝ) ≤ p n := by
      have hnat : n ≤ n.nth Nat.Prime := by
        have := Nat.add_two_le_nth_prime n
        omega
      dsimp only [p]
      exact_mod_cast hnat
    have hppos : 0 < p n := lt_of_lt_of_le (by linarith) hpge
    have hlo : log (n : ℝ) ≤ log (p n) :=
      Real.log_le_log (by linarith) hpge
    have hhi : log (p n) ≤ log (y n) := Real.log_le_log hppos hpu.le
    have hnonneg : 0 ≤ log (p n) - log (n : ℝ) := sub_nonneg.mpr hlo
    have hynonneg : 0 ≤ log (y n) - log (n : ℝ) := sub_nonneg.mpr (hlo.trans hhi)
    simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg hnonneg, abs_of_nonneg hynonneg]
    exact sub_le_sub_right hhi _
  have hlogp : (fun n => log (p n)) ~[atTop] (fun n : ℕ => log (n : ℝ)) :=
    hlogO.trans_isLittleO hlogy.isLittleO
  exact hmain.trans (Asymptotics.IsEquivalent.refl.mul hlogp)

/-- The exact child statement, from the limit form used by the proved platform
 theorem `prime_number_theorem_gap`. -/
theorem indexed_pnt_of_prime_number_theorem_gap
    (h : Tendsto (fun x : ℝ => realPrimeCount x / (x / log x)) atTop (𝓝 1)) :
    (fun n : ℕ => (n.nth Nat.Prime : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * log (n : ℝ)) :=
  indexed_pnt_of_realPrimeCount_isEquivalent (realPrimeCount_isEquivalent_of_tendsto h)

#print axioms realPrimeCount_isEquivalent_of_tendsto
#print axioms realPrimeCount_eq_primeCounting'_floor
#print axioms realPrimeCount_natCast
#print axioms realPrimeCount_nth_prime
#print axioms log_two_mul_natCast_mul_log_isEquivalent
#print axioms indexed_pnt_of_realPrimeCount_isEquivalent
#print axioms indexed_pnt_of_prime_number_theorem_gap

end Erdos4Analytic

open Filter Asymptotics Topology Real

/-- Direct proof of `Erdos4Analytic.indexed_pnt`, using the platform's proved
real-variable prime number theorem. -/
theorem solution :
    (fun n : ℕ => (n.nth Nat.Prime : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * log (n : ℝ)) := by
  apply Erdos4Analytic.indexed_pnt_of_prime_number_theorem_gap
  exact prime_number_theorem_gap

#print axioms solution
