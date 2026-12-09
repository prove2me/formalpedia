-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.geometricRecordIntegralSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:51.730697+00:00
-- url     : https://prove2.me/submissions/b4d1737f-ca86-4b48-b590-45ec7c981ed7

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

open MeasureTheory Set Function Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An antitone payoff in record level has its integral bounded by two
geometric sums whenever its values on the uniform level grid do. -/
theorem solution (F : ℝ → ℝ≥0∞) (hf : AntitoneOn F (Ici 0))
    (h l r : ℝ) (hh : 0 < h) (hl : 0 ≤ l) (hl1 : l < 1)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (hlo : ∀ n : ℕ, ENNReal.ofReal (l^(n+1)) ≤ F ((n+1 : ℝ)*h))
    (hhi : ∀ n : ℕ, F ((n : ℝ)*h) ≤ ENNReal.ofReal (r^n)) :
    ENNReal.ofReal (h*l/(1-l)) ≤ (∫⁻ y in Ioi (0 : ℝ), F y) ∧
      (∫⁻ y in Ioi (0 : ℝ), F y) ≤ ENNReal.ofReal (h/(1-r)) := by
  let a (n : ℕ) := (n : ℝ)*h
  let E (n : ℕ) := Ioc (a n) (a (n+1))
  have ham : Monotone a := fun i j hij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le
  have ha0 (n : ℕ) : 0 ≤ a n := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hInf : ¬BddAbove (range a) := by
    rintro ⟨k,hk⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (k/h)
    exact ((div_lt_iff₀ hh).mp hn).not_ge (hk (mem_range_self n))
  have hU : (⋃ n, E n) = Ioi (0 : ℝ) := by
    simpa [E,a,Nat.succ_eq_add_one] using
      iUnion_Ioc_map_succ_eq_Ioi (f := a) (fun n => ham zero_le) hInf
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · apply Set.disjoint_left.mpr
      intro y hyI hyJ
      exact hyJ.1.not_ge (hyI.2.trans (ham h))
    · apply Disjoint.symm
      apply Set.disjoint_left.mpr
      intro y hyJ hyI
      exact hyI.1.not_ge (hyJ.2.trans (ham h))
  have hVol (n : ℕ) : volume (E n) = ENNReal.ofReal h := by
    dsimp [E,a]
    rw [Real.volume_Ioc,Nat.cast_succ]
    congr 1
    ring
  have hsplit : (∫⁻ y in Ioi (0 : ℝ), F y) = ∑' n, ∫⁻ y in E n, F y := by
    rw [←hU,lintegral_iUnion (fun _ => measurableSet_Ioc) hdis F]
  have hlo' (n : ℕ) : ENNReal.ofReal (l^(n+1)) ≤ F (a (n+1)) := by
    simpa [a] using hlo n
  have hLower (n : ℕ) : ENNReal.ofReal (h*l^(n+1)) ≤ ∫⁻ y in E n, F y := by
    have H := setLIntegral_mono' (μ := volume) (g := F) measurableSet_Ioc (fun y hy =>
      (hlo' n).trans (hf ((ha0 n).trans hy.1.le) (ha0 (n+1)) hy.2))
    simpa only [lintegral_const, Measure.restrict_apply_univ, ←show E n = Ioc (a n) (a (n+1)) from rfl, hVol,←ENNReal.ofReal_mul (pow_nonneg hl _),mul_comm (l^(n+1)) h] using H
  have hUpper (n : ℕ) : (∫⁻ y in E n, F y) ≤ ENNReal.ofReal (h*r^n) := by
    have H := setLIntegral_mono' (μ := volume) (s := E n) (f := F) measurableSet_Ioc (fun y hy =>
      (hf (ha0 n) ((ha0 n).trans hy.1.le) hy.1.le).trans (hhi n))
    simpa only [lintegral_const, Measure.restrict_apply_univ, ←show E n = Ioc (a n) (a (n+1)) from rfl, hVol,←ENNReal.ofReal_mul (pow_nonneg hr _),mul_comm (r^n) h] using H
  have hL : (∑' n : ℕ, ENNReal.ofReal (h*l^(n+1))) = ENNReal.ofReal (h*l/(1-l)) := by
    have he (n : ℕ) : h*l^(n+1) = (h*l)*l^n := by rw [pow_succ]; ring
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (mul_nonneg hh.le hl) (pow_nonneg hl _))
      ((summable_geometric_of_lt_one hl hl1).mul_left (h*l)),tsum_mul_left,tsum_geometric_of_lt_one hl hl1]
    rw [div_eq_mul_inv]
  have hR : (∑' n : ℕ, ENNReal.ofReal (h*r^n)) = ENNReal.ofReal (h/(1-r)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hh.le (pow_nonneg hr _))
      ((summable_geometric_of_lt_one hr hr1).mul_left h),tsum_mul_left,tsum_geometric_of_lt_one hr hr1]
    rw [div_eq_mul_inv]
  rw [hsplit,←hL,←hR]
  exact ⟨ENNReal.tsum_le_tsum hLower, ENNReal.tsum_le_tsum hUpper⟩
