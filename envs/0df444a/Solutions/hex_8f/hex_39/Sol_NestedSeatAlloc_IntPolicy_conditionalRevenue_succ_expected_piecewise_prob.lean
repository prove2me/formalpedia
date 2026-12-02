-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.conditionalRevenue_succ_expected_piecewise_prob
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:11:59.615729+00:00
-- url     : https://prove2.me/submissions/09a56bf8-f127-4f9c-94b3-7c45e30bfa16

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Theorems.hex_87.hex_40.Thm_revenue_joint_measurable
import Theorems.hex_15.hex_0a.Thm_revenue_update_of_gt

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy

private theorem revenue_bounded_on_bounded_seats (f p : ℕ → ℝ) (n : ℕ) :
    ∀ S : ℝ, 0 ≤ S → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : ℕ → ℝ), (∀ i, 0 ≤ x i) → ∀ s : ℝ, |s| ≤ S →
        |revenue f p x n s| ≤ C := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro S hS
    refine ⟨0, le_rfl, ?_⟩
    intro x hx s hs
    simp [revenue]
  | one =>
    intro S hS
    refine ⟨|f 1| * S, mul_nonneg (abs_nonneg _) hS, ?_⟩
    intro x hx s hs
    simp only [revenue]
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (hx 1)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact le_trans (le_of_not_gt h) (le_trans (le_abs_self s) hs)
  | more n ih ihnext =>
    intro S hS
    let B : ℝ := S + |p (n + 1)|
    have hB : 0 ≤ B := add_nonneg hS (abs_nonneg _)
    have hSB : S ≤ B := le_add_of_nonneg_right (abs_nonneg _)
    have hpB : |p (n + 1)| ≤ B := le_add_of_nonneg_left hS
    obtain ⟨C, hC, hbound⟩ := ihnext B hB
    refine ⟨B * |f (n + 2)| + C,
      add_nonneg (mul_nonneg hB (abs_nonneg _)) hC, ?_⟩
    intro x hx s hs
    have hsB : |s| ≤ B := le_trans hs hSB
    have hmul : 0 ≤ B * |f (n + 2)| := mul_nonneg hB (abs_nonneg _)
    simp only [revenue]
    split_ifs with hfirst hsecond
    · exact le_trans (hbound x hx s hsB) (le_add_of_nonneg_left hmul)
    · have hsp : |s - p (n + 1)| ≤ B := by
        calc
          |s - p (n + 1)| ≤ |s| + |p (n + 1)| := abs_sub _ _
          _ ≤ B := by dsimp [B]; linarith
      calc
        |(s - p (n + 1)) * f (n + 2) + revenue f p x (n + 1) (p (n + 1))| ≤
            |(s - p (n + 1)) * f (n + 2)| + |revenue f p x (n + 1) (p (n + 1))| :=
          abs_add_le _ _
        _ = |s - p (n + 1)| * |f (n + 2)| + |revenue f p x (n + 1) (p (n + 1))| := by
          rw [abs_mul]
        _ ≤ B * |f (n + 2)| + C :=
          add_le_add (mul_le_mul_of_nonneg_right hsp (abs_nonneg _))
            (hbound x hx (p (n + 1)) hpB)
    · have hxs : x (n + 2) ≤ s - p (n + 1) := by
        have h := le_of_not_gt hsecond
        linarith
      have hxB : x (n + 2) ≤ B := by
        calc
          x (n + 2) ≤ s - p (n + 1) := hxs
          _ ≤ |s - p (n + 1)| := le_abs_self _
          _ ≤ |s| + |p (n + 1)| := abs_sub _ _
          _ ≤ B := by dsimp [B]; linarith
      have hrem : |s - x (n + 2)| ≤ B := by
        apply abs_le.mpr
        constructor
        · have hlo := (abs_le.mp hpB).1
          linarith
        · have hhi := (abs_le.mp hsB).2
          have hx0 := hx (n + 2)
          linarith
      calc
        |x (n + 2) * f (n + 2) + revenue f p x (n + 1) (s - x (n + 2))| ≤
            |x (n + 2) * f (n + 2)| + |revenue f p x (n + 1) (s - x (n + 2))| :=
          abs_add_le _ _
        _ = x (n + 2) * |f (n + 2)| + |revenue f p x (n + 1) (s - x (n + 2))| := by
          rw [abs_mul, abs_of_nonneg (hx (n + 2))]
        _ ≤ B * |f (n + 2)| + C :=
          add_le_add (mul_le_mul_of_nonneg_right hxB (abs_nonneg _))
            (hbound x hx (s - x (n + 2)) hrem)

private theorem revenue_integrable_arbitrary_policy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ)
    (hX : ∀ i, Measurable (X i)) (hnonneg : ∀ i ω, 0 ≤ X i ω)
    (n : ℕ) (s : ℝ) : Integrable (fun ω => revenue f p (fun i => X i ω) n s) P := by
  have hx : Measurable (fun ω => fun i => X i ω) := measurable_pi_lambda _ hX
  have hm : Measurable (fun ω => revenue f p (fun i => X i ω) n s) :=
    (revenue_joint_measurable f p n).comp (hx.prodMk measurable_const)
  obtain ⟨C, hC, hbound⟩ := revenue_bounded_on_bounded_seats f p n |s| (abs_nonneg s)
  apply Integrable.of_bound hm.aestronglyMeasurable C
  exact Filter.Eventually.of_forall (fun ω => by
    simpa only [Real.norm_eq_abs] using
      hbound (fun i => X i ω) (fun i => hnonneg i ω) s (le_refl _))

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ)
    (hM : IsSeatModel P X f) (k : ℕ) (hk : 1 ≤ k) (y s : ℝ) :
    condRevenue P X f p (k + 1) y s =
      (if s < p k then expRevenue P X f p k s
       else if s < p k + y then
         (s - p k) * f (k + 1) + expRevenue P X f p k (p k)
       else y * f (k + 1) + expRevenue P X f p k (s - y)) := by
  letI : IsProbabilityMeasure P := hM.isProb
  have hInt (t : ℝ) : Integrable (fun ω => revenue f p (fun i => X i ω) k t) P :=
    revenue_integrable_arbitrary_policy P X f p hM.meas hM.nonneg k t
  have hpoint (ω : Ω) :
      revenue f p (Function.update (fun i => X i ω) (k + 1) y) (k + 1) s =
      (if s < p k then revenue f p (fun i => X i ω) k s
       else if s < p k + y then
         (s - p k) * f (k + 1) + revenue f p (fun i => X i ω) k (p k)
       else y * f (k + 1) + revenue f p (fun i => X i ω) k (s - y)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hleft := revenue_update_of_gt f p (fun i => X i ω)
      (m + 1) (m + 2) (by omega) y s
    have hmid := revenue_update_of_gt f p (fun i => X i ω)
      (m + 1) (m + 2) (by omega) y (p (m + 1))
    have hright := revenue_update_of_gt f p (fun i => X i ω)
      (m + 1) (m + 2) (by omega) y (s - y)
    simpa [revenue, Function.update_self, hleft, hmid, hright]
  unfold condRevenue
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  by_cases hfirst : s < p k
  · simp only [hfirst, if_pos, expRevenue]
  · by_cases hsecond : s < p k + y
    · simp only [hfirst, hsecond, if_false, if_true]
      rw [integral_add (integrable_const _) (hInt (p k))]
      simp [expRevenue]
    · simp only [hfirst, hsecond, if_false]
      rw [integral_add (integrable_const _) (hInt (s - y))]
      simp [expRevenue]
