-- Prove2me | solution 1 for ConformalBeyondExchangeability.inverse_bernoulli_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:07:43.965926+00:00
-- url     : https://prove2.me/submissions/763ae56e-b7b2-437e-8e35-b5e37308bdd5

import Mathlib
import Definitions.hex_7e.hex_3e.Def_ConformalBeyondExchangeability_Basic

open MeasureTheory

namespace ConformalBeyondExchangeability

theorem _root_.solution {n : ℕ} (p a : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hapos : 0 < ∑ i, a i) :
    (∑ i, a i + 1) / (∑ i, a i * p i + 1) ≤ bernoulliExp p (invBernoulliRatio a) ∧
      ENNReal.ofReal (bernoulliExp p (invBernoulliRatio a)) ≤
        ENNReal.ofReal (∑ i, a i) / ENNReal.ofReal (∑ i, a i * p i) := by
  classical
  let f (i : Fin n) (b : Bool) := if b then p i else 1 - p i
  let q (b : Fin n → Bool) := ∏ i, f i (b i)
  let S (b : Fin n → Bool) := ∑ i, a i * (if b i then 1 else 0)
  let M := ∑ i, a i * p i
  let A := ∑ i, a i
  have hq b : 0 ≤ q b := Finset.prod_nonneg fun i _ => by
    dsimp [f]
    split <;> linarith [(hp i).1, (hp i).2]
  have hnorm : ∑ b, q b = 1 := by
    simpa [q, f, Fintype.sum_bool] using (Fintype.prod_sum f).symm
  have hmean : ∑ b, q b * S b = M := by
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    let g (j : Fin n) (v : Bool) := f j v * (if j = i then (if v then a i else 0) else 1)
    calc
      _ = ∑ b : Fin n → Bool, ∏ j, g j (b j) := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [g, Finset.prod_mul_distrib, q, Finset.prod_ite_eq', Finset.mem_univ, if_true]
        cases b i <;> simp
      _ = ∏ j, ∑ v, g j v := (Fintype.prod_sum g).symm
      _ = _ := by
        have e j : ∑ v, g j v = if j = i then a i * p i else 1 := by
          by_cases h : j = i <;> simp [g, f, Fintype.sum_bool, h, mul_comm]
        simp_rw [e]
        simp
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (ha j).1 (hp j).1
  have hS b : 0 ≤ S b := Finset.sum_nonneg fun j _ => mul_nonneg (ha j).1 (by split <;> norm_num)
  change (A+1)/(M+1) ≤ ∑ b, q b * ((A+1)/(S b+1)) ∧ _
  constructor
  · have ht b : (A+1) * (2*(M+1)-(S b+1)) / (M+1)^2 ≤ (A+1)/(S b+1) := by
      have hs := hS b
      have hpos : 0 < A+1 := by dsimp [A]; linarith
      field_simp [show 0 < M+1 by linarith, show 0 < S b+1 by linarith]
      nlinarith [mul_nonneg hpos.le (sq_nonneg (M - S b))]
    calc
      _ = ∑ b, q b * ((A+1) * (2*(M+1)-(S b+1)) / (M+1)^2) := by
        have eqn b : q b * ((A+1) * (2*(M+1)-(S b+1)) / (M+1)^2) =
            ((2*M+1)*q b - q b * S b) * ((A+1)/(M+1)^2) := by ring
        simp_rw [eqn]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm, hmean]
        field_simp [show M+1 ≠ 0 by linarith]
        <;> ring
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ht b) (hq b)
  · by_cases hz : M = 0
    · change _ ≤ ENNReal.ofReal A / ENNReal.ofReal M
      rw [hz, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr (show 0 < A from hapos))]
      exact le_top
    · have hm : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
      have ha0 : 0 < A := hapos
      let r := M/A
      have hr : 0 < r := div_pos hm ha0
      have hr1 : r ≤ 1 := by
        apply (div_le_one ha0).2
        exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (ha j).1 (hp j).2
      have cont b : Continuous (fun x : ℝ => q b * x ^ S b) :=
        continuous_const.mul (Real.continuous_rpow_const (hS b))
      have point (x : ℝ) (hx : 0 < x) : ∑ b, q b * x^S b ≤ (r*x+(1-r))^A := by
        let z j := (1-p j) + p j*x
        have hz' j : 0 ≤ z j := add_nonneg (sub_nonneg.mpr (hp j).2) (mul_nonneg (hp j).1 hx.le)
        calc
          _ = ∏ j, ((1-p j) + p j*x^a j) := by
            let g j (v : Bool) := f j v * x ^ (a j * (if v then 1 else 0))
            have eqn b : q b * x^S b = ∏ j, g j (b j) := by
              rw [show x^S b = _ from Real.rpow_sum_of_pos hx _ _, ← Finset.prod_mul_distrib]
            simp_rw [eqn]
            rw [← Fintype.prod_sum]
            simp [g, f, Fintype.sum_bool, add_comm]
          _ ≤ ∏ j, (z j)^(a j) := by
            apply Finset.prod_le_prod
            · intro j _
              exact add_nonneg (sub_nonneg.mpr (hp j).2) (mul_nonneg (hp j).1 (Real.rpow_nonneg hx.le _))
            intro j _
            have hh := (Real.concaveOn_rpow (ha j).1 (ha j).2).2
              (show (1:ℝ) ∈ Set.Ici 0 by simp) (show x ∈ Set.Ici 0 from hx.le)
              (sub_nonneg.mpr (hp j).2) (hp j).1 (sub_add_cancel 1 (p j))
            simpa [z, smul_eq_mul] using hh
          _ ≤ _ := by
            have hh := Real.geom_mean_le_arith_mean Finset.univ a z (fun j _ => (ha j).1) ha0 (fun j _ => hz' j)
            have eqn : (∑ j, a j*z j)/A = r*x+(1-r) := by
              have e j : a j*z j = a j - a j*p j + a j*p j*x := by dsimp [z]; ring
              simp_rw [e]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
              change (A-M+M*x)/A = M/A*x+(1-M/A)
              field_simp
              <;> ring
            change (∏ j, z j^a j)^A⁻¹ ≤ _ at hh
            rw [eqn] at hh
            have hh' := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hz' j) _) _) hh ha0.le
            rwa [← Real.rpow_mul (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hz' j) _), inv_mul_cancel₀ ha0.ne', Real.rpow_one] at hh'
      have ig := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one
        (Continuous.intervalIntegrable (continuous_finset_sum _ fun b _ => cont b) _ _)
        (Continuous.intervalIntegrable ((Real.continuous_rpow_const ha0.le).comp
          ((continuous_const.mul continuous_id).add continuous_const)) _ _)
        (fun x hx => point x hx.1)
      have eqInt b : (∫ x in (0:ℝ)..1, q b * x^S b) = q b / (S b+1) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [hS b]))]
        simp [Real.zero_rpow (show S b+1 ≠ 0 by linarith [hS b]), div_eq_mul_inv]
      rw [intervalIntegral.integral_finsetSum (fun b _ => (cont b).intervalIntegrable _ _)] at ig
      simp_rw [eqInt] at ig
      change (∑ b, q b / (S b+1)) ≤ ∫ x in (0:ℝ)..1, (r*x+(1-r))^A at ig
      rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x^A) hr.ne' (1-r),
        integral_rpow (Or.inl (by linarith : -1 < A))] at ig
      simp only [mul_zero, zero_add, mul_one, add_sub_cancel, Real.one_rpow, smul_eq_mul] at ig
      have hv : 0 ≤ (1-r)^(A+1) := Real.rpow_nonneg (sub_nonneg.mpr hr1) _
      change ENNReal.ofReal (∑ b, q b * ((A+1)/(S b+1))) ≤ ENNReal.ofReal A / ENNReal.ofReal M
      rw [← ENNReal.ofReal_div_of_pos hm]
      apply ENNReal.ofReal_le_ofReal
      have e b : q b * ((A+1)/(S b+1)) = (q b / (S b+1)) * (A+1) := by ring
      simp_rw [e]
      rw [← Finset.sum_mul]
      calc
        _ ≤ (r⁻¹*((1-(1-r)^(A+1))/(A+1)))*(A+1) := mul_le_mul_of_nonneg_right ig (by linarith)
        _ ≤ A/M := by
          rw [mul_assoc, div_mul_cancel₀ _ (by linarith : A+1 ≠ 0)]
          change (M/A)⁻¹ * _ ≤ A/M
          rw [inv_div]
          exact mul_le_of_le_one_right (div_nonneg ha0.le hm.le) (by linarith)

end ConformalBeyondExchangeability
