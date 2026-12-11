-- Prove2me | solution 1 for PolynomialPSM.distance_entropy_gap
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-12-10T20:38:49.559717+00:00
-- url     : https://prove2.me/submissions/76c90e23-ec1a-497a-b1e9-f32b8eeb6371

import Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
open Filter Finset

namespace PolynomialPSM
namespace DistanceEntropy

private noncomputable def alternatingSum (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f j

private theorem alternatingSum_succ (n : ℕ) (f : ℕ → ℝ) :
    alternatingSum (n + 1) f = alternatingSum n f - alternatingSum n (fun j => f (j + 1)) := by
  have hPascal (j : ℕ) :
      (-1 : ℝ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℝ) * f (j + 1) =
        (-1 : ℝ) ^ (j + 1) * (n.choose (j + 1) : ℝ) * f (j + 1) -
        (-1 : ℝ) ^ j * (n.choose j : ℝ) * f (j + 1) := by
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  have hLeading :
      (∑ j ∈ range (n + 1), (-1 : ℝ) ^ (j + 1) * (n.choose (j + 1) : ℝ) * f (j + 1)) + f 0 =
        alternatingSum n f := by
    calc
      _ = ∑ j ∈ range (n + 1 + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * f j := by
        conv => rhs; rw [sum_range_succ']
        simp
      _ = _ := by
        rw [sum_range_succ]
        simp [alternatingSum]
  unfold alternatingSum at ⊢
  conv => lhs; rw [sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, hPascal, sum_sub_distrib]
  unfold alternatingSum at hLeading
  rw [← hLeading]
  ring

private theorem alternatingSum_sub (n : ℕ) (f g : ℕ → ℝ) :
    alternatingSum n (fun j => f j - g j) = alternatingSum n f - alternatingSum n g := by
  simp [alternatingSum, mul_sub, sum_sub_distrib]

private theorem alternatingSum_const (n : ℕ) (c : ℝ) : alternatingSum (n + 1) (fun _ => c) = 0 := by
  rw [alternatingSum_succ, sub_self]

private noncomputable def logSum (n : ℕ) (x : ℝ) : ℝ :=
  alternatingSum n (fun j => Real.log (x + j))

private noncomputable def reciprocalSum (n : ℕ) (x : ℝ) : ℝ :=
  alternatingSum n (fun j => (x + j)⁻¹)

private noncomputable def risingProduct (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ range (n + 1), (x + j)

private theorem risingProduct_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < risingProduct n x := by
  exact prod_pos (fun j _ => add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg j))

private theorem risingProduct_succ_right (n : ℕ) (x : ℝ) :
    risingProduct (n + 1) x = risingProduct n x * (x + (n + 1 : ℕ)) := by
  rw [risingProduct, prod_range_succ, risingProduct]

private theorem risingProduct_succ_left (n : ℕ) (x : ℝ) :
    risingProduct (n + 1) x = risingProduct n (x + 1) * x := by
  rw [risingProduct, prod_range_succ', risingProduct, Nat.cast_zero, add_zero]
  congr 1
  apply prod_congr rfl
  intro j _
  push_cast
  ring

private theorem reciprocalSum_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    reciprocalSum n x = (n.factorial : ℝ) / risingProduct n x := by
  induction n generalizing x with
  | zero => simp [reciprocalSum, alternatingSum, risingProduct]
  | succ n ih =>
    have hsucc : reciprocalSum (n + 1) x = reciprocalSum n x - reciprocalSum n (x + 1) := by
      unfold reciprocalSum
      rw [alternatingSum_succ]
      congr 1
      apply congrArg (alternatingSum n)
      funext j
      push_cast
      ring
    have hx1 : 0 < x + 1 := by positivity
    have hprod : risingProduct (n + 1) x ≠ 0 := (risingProduct_pos _ hx).ne'
    rw [hsucc, ih hx, ih hx1, Nat.factorial_succ, Nat.cast_mul]
    calc
      _ = (n.factorial : ℝ) * (x + (n + 1 : ℕ)) / risingProduct (n + 1) x -
          (n.factorial : ℝ) * x / risingProduct (n + 1) x := by
        congr 1
        · rw [risingProduct_succ_right]
          field_simp [(risingProduct_pos n hx).ne', show x + (n + 1 : ℕ) ≠ 0 by positivity]
        · rw [risingProduct_succ_left]
          field_simp [(risingProduct_pos n hx1).ne', hx.ne']
      _ = _ := by rw [← sub_div]; ring

private theorem hasDerivAt_logSum (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logSum n) ((n.factorial : ℝ) / risingProduct n x) x := by
  rw [← reciprocalSum_eq n hx]
  unfold logSum reciprocalSum alternatingSum
  apply HasDerivAt.fun_sum
  intro j _
  have h := (Real.hasDerivAt_log (show x + (j : ℝ) ≠ 0 by positivity)).comp x
    ((hasDerivAt_id x).add_const (j : ℝ))
  simpa only [Function.comp_def, id_eq, mul_one] using
    h.const_mul ((-1 : ℝ) ^ j * (n.choose j : ℝ))

private theorem risingProduct_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    risingProduct n x ≤ ((n + 1).factorial : ℝ) * x ^ (n + 1) := by
  calc
    _ ≤ ∏ j ∈ range (n + 1), ((j + 1 : ℕ) : ℝ) * x := by
      apply Finset.prod_le_prod
      · intro j _
        positivity
      · intro j _
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hx)]
    _ = _ := by
      rw [prod_mul_distrib, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      simp

private theorem reciprocalSum_lower (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    1 / (((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) ≤ (n.factorial : ℝ) / risingProduct n x := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hden : 0 < risingProduct n x := risingProduct_pos n hx'
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hnum : 0 < (((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) := by positivity
  apply (div_le_div_iff₀ hnum hden).2
  have h := risingProduct_le n hx
  rw [Nat.factorial_succ, Nat.cast_mul] at h
  simpa [mul_comm, mul_assoc, mul_left_comm] using h

private theorem tendsto_logSum_succ (n : ℕ) : Tendsto (logSum (n + 1)) atTop (𝓝 0) := by
  have hEq : logSum (n + 1) =ᶠ[atTop] fun x =>
      alternatingSum (n + 1) (fun j => Real.log (1 + j * x⁻¹)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have hj (j : ℕ) : Real.log (1 + j * x⁻¹) = Real.log (x + j) - Real.log x := by
      rw [show 1 + (j : ℝ) * x⁻¹ = (x + j) / x by field_simp [hx'.ne'], Real.log_div]
      · positivity
      · exact hx'.ne'
    simp_rw [hj, alternatingSum_sub, alternatingSum_const, sub_zero, logSum]
  apply Tendsto.congr' hEq.symm
  have hj (j : ℕ) : Tendsto (fun x : ℝ => Real.log (1 + j * x⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul (j : ℝ))
    have h1 : Tendsto (fun x : ℝ => 1 + j * x⁻¹) atTop (𝓝 1) := by simpa using h
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have h := tendsto_finsetSum (range (n + 1 + 1)) (fun j _ =>
    (hj j).const_mul ((-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)))
  simpa [alternatingSum] using h

private theorem hasDerivAt_inversePower (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ => (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) * (z ^ m)⁻¹)
      (-(1 / (((m + 1 : ℕ) : ℝ) * x ^ (m + 1)))) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := ((hasDerivAt_pow (m + 1) x).inv (pow_ne_zero _ hx.ne')).const_mul
    (1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ)))
  convert h using 1 <;> first
    | rfl
    | simp only [Nat.add_sub_cancel, pow_succ' x (m + 1), pow_succ' x m]
      field_simp [hx.ne', pow_ne_zero _ hx.ne', show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        show ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 by positivity]

/-- A finite-difference logarithm bound. The derivative is a reciprocal rising product,
which dominates the derivative of the inverse-power comparison function. -/
private theorem logSum_bound (n : ℕ) :
    1 / ((((n + 1 : ℕ) : ℝ)) * ((n + 1 + 1 : ℕ) : ℝ)) ≤ -logSum (n + 1) 1 := by
  let m := n + 1
  let c : ℝ := 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
  let f (x : ℝ) := logSum m x + c * (x ^ m)⁻¹
  have hDeriv (x : ℝ) (hx : 0 < x) : HasDerivAt f
      ((m.factorial : ℝ) / risingProduct m x - 1 / (((m + 1 : ℕ) : ℝ) * x ^ (m + 1))) x := by
    exact (hasDerivAt_logSum m hx).add (hasDerivAt_inversePower m (Nat.succ_pos n) hx)
  have hMono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact (hDeriv x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 1 ≤ x := interior_subset hx
      exact (hDeriv x (zero_lt_one.trans_le hx')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 ≤ x := interior_subset hx
      rw [(hDeriv x (zero_lt_one.trans_le hx')).deriv]
      exact sub_nonneg.mpr (reciprocalSum_lower m hx')
  have hPow : Tendsto (fun x : ℝ => (x ^ m)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow, show m ≠ 0 from Nat.succ_ne_zero n] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow m
  have hLim : Tendsto f atTop (𝓝 0) := by
    simpa [f, m] using (tendsto_logSum_succ n).add (hPow.const_mul c)
  have hOne : f 1 ≤ 0 := ge_of_tendsto hLim (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact hMono (by simp) hx hx)
  have hAtOne : f 1 = logSum m 1 + c := by simp [f]
  rw [hAtOne] at hOne
  change c ≤ -logSum m 1
  linarith

private theorem entropy_difference (n : ℕ) :
    distanceEntropy (n + 1 + 1) true - distanceEntropy (n + 1 + 1) false =
      1 / ((2 : ℝ) ^ n * Real.log 2) * (-logSum (n + 1) 1) := by
  classical
  let m := n + 1
  let k := m + 1
  let a : ℝ := (2 : ℝ) ^ n
  let den : ℝ := (k : ℝ) * a
  let logTwo := Real.log (2 : ℝ)
  let term (d : ℕ) := (k.choose d : ℝ) * (-(((d : ℝ) / den) * Real.log ((d : ℝ) / den)) / logTwo)
  have hk : k - 2 = n := by dsimp [k, m]; omega
  have hden : 0 < den := by dsimp [den, a, k, m]; positivity
  have hlog : 0 < logTwo := Real.log_pos (by norm_num)
  have hsign (d : ℕ) :
      (if d % 2 = 1 then term d else 0) - (if d % 2 = 1 then 0 else term d) =
        (-(-1 : ℝ) ^ d) * term d := by
    rw [neg_one_pow_eq_pow_mod_two d]
    by_cases hd : d % 2 = 1
    · simp [hd]
    · have hz : d % 2 = 0 := by omega
      simp [hz]
  have hTerms : distanceEntropy k true - distanceEntropy k false =
      ∑ d ∈ Icc 1 k, (-(-1 : ℝ) ^ d) * term d := by
    unfold distanceEntropy
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    by_cases hd : d % 2 = 1
    · simpa [term, den, a, hk, logTwo, hd, show d % 2 ≠ 0 by omega] using hsign d
    · simpa [term, den, a, hk, logTwo, hd, show d % 2 = 0 by omega] using hsign d
  have hRange : (∑ d ∈ Icc 1 k, (-(-1 : ℝ) ^ d) * term d) =
      ∑ j ∈ range (m + 1), (-(-1 : ℝ) ^ (j + 1)) * term (j + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.add_comm 1]
    rfl
  have hmcoeff : (k : ℝ) / (den * logTwo) = 1 / (a * logTwo) := by
    unfold den
    field_simp [show (k : ℝ) ≠ 0 by dsimp [k, m]; positivity,
      show a ≠ 0 by dsimp [a]; positivity, hlog.ne']
  have hTerm (j : ℕ) :
      (-(-1 : ℝ) ^ (j + 1)) * term (j + 1) =
        -((k : ℝ) / (den * logTwo) *
          ((-1 : ℝ) ^ j * (m.choose j : ℝ) * Real.log ((j + 1 : ℕ) / den))) := by
    have hcoeff : (k : ℝ) * (m.choose j : ℝ) = (k.choose (j + 1) : ℝ) * (j + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    unfold term
    rw [pow_succ]
    calc
      _ = -(((-1 : ℝ) ^ j * ((k.choose (j + 1) : ℝ) * (j + 1 : ℕ))) *
          Real.log ((j + 1 : ℕ) / den) / (den * logTwo)) := by ring
      _ = _ := by rw [← hcoeff]; ring
  have hNormalize : alternatingSum m (fun j => Real.log ((j + 1 : ℕ) / den)) = logSum m 1 := by
    have heq (j : ℕ) : Real.log ((j + 1 : ℕ) / den) = Real.log (1 + (j : ℝ)) - Real.log den := by
      rw [Real.log_div (by positivity) hden.ne', Nat.cast_add, Nat.cast_one, add_comm (j : ℝ)]
    simp_rw [heq, alternatingSum_sub, show m = n + 1 from rfl, alternatingSum_const, sub_zero, logSum]
  change distanceEntropy k true - distanceEntropy k false = (1 / (a * logTwo)) * (-logSum m 1)
  rw [hTerms, hRange]
  simp_rw [hTerm, sum_neg_distrib, ← mul_sum]
  change -((k : ℝ) / (den * logTwo) * alternatingSum m _) = _
  rw [hNormalize, hmcoeff, mul_neg]

end DistanceEntropy

open DistanceEntropy in
/-- The gap between the odd- and even-distance transcript entropies in bits. -/
theorem distanceEntropyGap : EntropyGap := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 1 := ⟨k - 2, by omega⟩
  rw [entropy_difference]
  have h : 0 < (2 : ℝ) ^ n * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logSum_bound n) (one_div_nonneg.mpr h.le))
  rw [show n + 1 + 1 - 2 = n by omega, show n + 1 + 1 - 1 = n + 1 by omega]
  ring_nf
  exact le_rfl

end PolynomialPSM

theorem solution : PolynomialPSM.EntropyGap := PolynomialPSM.distanceEntropyGap
