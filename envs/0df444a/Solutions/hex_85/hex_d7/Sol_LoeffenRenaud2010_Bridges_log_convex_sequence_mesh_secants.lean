-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_convex_sequence_mesh_secants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:49:57.617119+00:00
-- url     : https://prove2.me/submissions/bfd63618-56f3-40e4-96ca-8fcfc42165dc

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem solution (v : ℕ → ℝ)
    (hp : ∀ j : ℕ, 0 < j → 0 < v j)
    (hLC : ∀ j : ℕ, 0 < j → (v (j+1))^2 ≤ v j * v (j+2))
    (h : ℝ) (hh : 0 < h) (i j k : ℕ)
    (hi : 0 < i) (hij : i < j) (hjk : j < k) :
    (Real.log (v j) - Real.log (v i)) / ((j : ℝ)*h - (i : ℝ)*h) ≤
      (Real.log (v k) - Real.log (v j)) / ((k : ℝ)*h - (j : ℝ)*h) := by
  let L (n : ℕ) := Real.log (v n)
  let d (n : ℕ) := L (n+2) - L (n+1)
  have hd : Monotone d := by
    apply monotone_nat_of_le_succ
    intro n
    have H := Real.log_le_log (pow_pos (hp (n+1+1) (by omega)) 2) (hLC (n+1) (by omega))
    rw [Real.log_pow, Real.log_mul (hp _ (by omega)).ne' (hp _ (by omega)).ne'] at H
    change L (n+2) - L (n+1) ≤ L (n+1+2) - L (n+1+1)
    have h1 : n+1+1 = n+2 := by omega
    rw [h1] at H ⊢
    norm_num at H
    linarith
  have hD (n : ℕ) (hn : 0 < n) : d (n-1) = L (n+1) - L n := by
    have h1 : n - 1 + 1 = n := by omega
    have h2 : n - 1 + 2 = n + 1 := by omega
    simp only [d, h1, h2]
  have hL : L j - L i ≤ ((j : ℝ) - i) * d (j-1) := by
    rw [← Finset.sum_Ico_sub L hij.le]
    have H : (∑ t ∈ Finset.Ico i j, (L (t+1) - L t)) ≤
        ∑ _t ∈ Finset.Ico i j, d (j-1) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hit,htj⟩ := Finset.mem_Ico.mp ht
      rw [← hD t (hi.trans_le hit)]
      exact hd (by omega)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij.le] at H
    exact H
  have hR : ((k : ℝ) - j) * d (j-1) ≤ L k - L j := by
    rw [← Finset.sum_Ico_sub L hjk.le]
    have H : (∑ _t ∈ Finset.Ico j k, d (j-1)) ≤
        ∑ t ∈ Finset.Ico j k, (L (t+1) - L t) := by
      apply Finset.sum_le_sum
      intro t ht
      have hjt := (Finset.mem_Ico.mp ht).1
      rw [← hD t ((hi.trans hij).trans_le hjt)]
      exact hd (by omega)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hjk.le] at H
    exact H
  have hji : 0 < ((j : ℝ) - i) := sub_pos.mpr (by exact_mod_cast hij)
  have hkj : 0 < ((k : ℝ) - j) := sub_pos.mpr (by exact_mod_cast hjk)
  calc
    _ ≤ d (j-1) / h := by
      rw [← sub_mul, ← div_div]
      apply (div_le_div_iff_of_pos_right hh).mpr
      exact (div_le_iff₀ hji).mpr (by simpa only [mul_comm] using hL)
    _ ≤ _ := by
      rw [← sub_mul, ← div_div]
      apply (div_le_div_iff_of_pos_right hh).mpr
      exact (le_div_iff₀ hkj).mpr (by simpa only [mul_comm] using hR)
