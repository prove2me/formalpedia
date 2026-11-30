-- Prove2me | solution 1 for Hadamard.ZeroCounting.card_zeros_le_of_maxModulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:46.450075+00:00
-- url     : https://prove2.me/submissions/8b377aff-021a-42a2-99b9-3f5fb0c3a56b

import Mathlib.Analysis.Complex.JensenFormula
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_11.hex_8d.Thm_Hadamard_norm_le_maxModulus_on_circle
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
namespace Hadamard
namespace ZeroCounting
open Metric MeromorphicOn
private lemma mul_card_le_sum_of_forall_le {α : Type*} (s : Finset α) (a : ℝ) (f : α → ℝ)
    (h : ∀ x ∈ s, a ≤ f x) : a * (s.card : ℝ) ≤ ∑ x ∈ s, f x := by
  classical
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert x s hx ih =>
      have hx' : a ≤ f x := h x (by simp [hx])
      have hs' : ∀ y ∈ s, a ≤ f y := by
        intro y hy
        exact h y (by simp [hy])
      have ih' : a * (s.card : ℝ) ≤ ∑ y ∈ s, f y := ih hs'
      -- `card (insert x s) = card s + 1`, `sum (insert x s) = f x + sum s`
      have hcard : ((insert x s).card : ℝ) = (s.card : ℝ) + 1 := by
        have : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hx
        exact_mod_cast this
      have hsum : (∑ y ∈ insert x s, f y) = f x + ∑ y ∈ s, f y := by
        simpa using (Finset.sum_insert (f := f) (s := s) (a := x) hx)
      -- Combine
      calc
        a * ((insert x s).card : ℝ)
            = a * ((s.card : ℝ) + 1) := by simp [hcard]
        _ = a * (s.card : ℝ) + a := by ring
        _ ≤ (∑ y ∈ s, f y) + f x := by
              exact add_le_add ih' hx'
        _ = f x + ∑ y ∈ s, f y := by ac_rfl
        _ = ∑ y ∈ insert x s, f y := by simp [hsum]
end ZeroCounting
end Hadamard
end

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
open Hadamard
open Hadamard.ZeroCounting
open Metric MeromorphicOn
namespace Hadamard.ZeroCounting
theorem _root_.solution (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf_entire : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (hM : (1 : ℝ) ≤ maxModulus f R) :
    (({u : ℂ |
          u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|)).support ∧ ‖u‖ ≤ R / 2} :
        Set ℂ).ncard : ℝ)
      ≤ (Real.log (maxModulus f R) - Real.log ‖f 0‖) / Real.log 2 := by
  classical
  -- Setup Jensen on `closedBall 0 R`.
  have hmer : MeromorphicOn f (closedBall (0 : ℂ) |R|) := fun z _ =>
    (hf_entire.analyticAt z).meromorphicAt
  have hCB0 : (0 : ℂ) ∈ closedBall (0 : ℂ) |R| := by
    simp [Metric.mem_closedBall, abs_nonneg R]
  have htrailing : meromorphicTrailingCoeffAt f 0 = f 0 := by
    simpa using (hf_entire.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero hf0
  have hdiv0 : MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) 0 = 0 := by
    -- `divisor` at `0` is `order.untop₀`, and the order is zero since `f 0 ≠ 0`.
    have horder0 : analyticOrderAt f 0 = 0 :=
      (hf_entire.analyticAt 0).analyticOrderAt_eq_zero.2 hf0
    have hmerOrder0 :
        meromorphicOrderAt f 0 = 0 := by
      simpa [horder0] using (hf_entire.analyticAt 0).meromorphicOrderAt_eq
    simp [MeromorphicOn.divisor_apply hmer hCB0, hmerOrder0]
  -- Jensen formula at the origin.
  have hjensen :
      Real.circleAverage (Real.log ‖f ·‖) 0 R
        = (∑ᶠ u, MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u * Real.log (R * ‖u‖⁻¹))
          + Real.log ‖f 0‖ := by
    have :=
      MeromorphicOn.circleAverage_log_norm (c := (0 : ℂ)) (R := R) (f := f)
        (by exact hR.ne') hmer
    -- simplify `‖0 - u‖ = ‖u‖`, divisor at 0, and trailing coefficient
    simpa [hdiv0, htrailing, norm_sub_rev, add_assoc, add_left_comm, add_comm, sub_eq_add_neg]
      using this
  -- Upper-bound the circle average by `log (maxModulus f R)` (pointwise, using `M ≥ 1`).
  have hCircleInt : CircleIntegrable (Real.log ‖f ·‖) 0 R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) |R| := Metric.sphere_subset_closedBall hz
    exact hmer z hz'
  have havg_le :
      Real.circleAverage (Real.log ‖f ·‖) 0 R ≤ Real.log (maxModulus f R) := by
    refine
      Real.circleAverage_mono_on_of_le_circle (c := (0 : ℂ)) (R := R)
        (f := fun z => Real.log ‖f z‖) (a := Real.log (maxModulus f R)) hCircleInt ?_
    intro z hz
    have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos hR] using hz
    have hnorm : ‖f z‖ ≤ maxModulus f R := norm_le_maxModulus_on_circle f hf_entire.continuous hzR
    by_cases hfz : f z = 0
    · have hlogM_nonneg : 0 ≤ Real.log (maxModulus f R) := Real.log_nonneg hM
      simpa [hfz] using hlogM_nonneg
    · have hpos : 0 < ‖f z‖ := norm_pos_iff.2 hfz
      exact Real.log_le_log hpos hnorm
  -- Convert Jensen + `havg_le` into an upper bound on the finsum.
  have hsum_le :
      (∑ᶠ u, MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u * Real.log (R * ‖u‖⁻¹))
        ≤ Real.log (maxModulus f R) - Real.log ‖f 0‖ := by
    have := sub_le_sub_right havg_le (Real.log ‖f 0‖)
    -- `circleAverage = sum + log‖f0‖`
    -- so `sum = circleAverage - log‖f0‖`.
    simpa [hjensen, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  -- Lower-bound the same finsum by `log 2 * (number of zeros with ‖u‖ ≤ R/2)`.
  let D : Function.locallyFinsuppWithin (closedBall (0 : ℂ) |R|) ℤ :=
    MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|)
  have hD_fin : (D.support : Set ℂ).Finite :=
    D.finiteSupport (isCompact_closedBall (0 : ℂ) |R|)
  have hD_nonneg : 0 ≤ D := by
    -- analytic ⇒ nonnegative divisor on the closed ball
    have hf_an : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |R|) := by
      intro z _
      exact hf_entire.analyticAt z
    exact hf_an.divisor_nonneg
  let S : Set ℂ := {u : ℂ | u ∈ D.support ∧ ‖u‖ ≤ R / 2}
  have hS_fin : S.Finite := by
    refine hD_fin.subset ?_
    intro u hu
    exact hu.1
  have hlog2_pos : 0 < Real.log 2 := by
    simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hsum_ge :
      (Real.log 2) * (hS_fin.toFinset.card : ℝ)
        ≤ (∑ᶠ u, D u * Real.log (R * ‖u‖⁻¹)) := by
    -- Expand the finsum as a finite sum over the support.
    have hsupp :
        (Function.support fun u => (D u : ℝ) * Real.log (R * ‖u‖⁻¹)) ⊆ hD_fin.toFinset := by
      intro u hu
      -- if the term is nonzero, then `D u ≠ 0`, hence `u ∈ D.support`
      have ht_ne : (D u : ℝ) * Real.log (R * ‖u‖⁻¹) ≠ 0 := (Function.mem_support.1 hu)
      have hDu : D u ≠ 0 := by
        intro hDu0
        apply ht_ne
        simp [hDu0]
      have huD : u ∈ D.support := by
        have : u ∈ Function.support (fun x : ℂ => D x) := (Function.mem_support.2 hDu)
        simpa [Function.locallyFinsuppWithin.support] using this
      exact hD_fin.mem_toFinset.2 huD
    -- Restrict the sum to the support finset.
    have hsum_eq :
        (∑ᶠ u, D u * Real.log (R * ‖u‖⁻¹))
          = ∑ u ∈ hD_fin.toFinset, (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
      simpa using
        (finsum_eq_sum_of_support_subset
          (f := fun u : ℂ => (D u : ℝ) * Real.log (R * ‖u‖⁻¹)) (s := hD_fin.toFinset) hsupp)
    -- Show each `u ∈ S` contributes at least `log 2`, and other terms are nonnegative.
    have hterm_ge : ∀ u ∈ hS_fin.toFinset, (Real.log 2 : ℝ) ≤ (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
      intro u hu
      have huS : u ∈ S := (hS_fin.mem_toFinset).1 hu
      have hDu_ne : D u ≠ 0 := by
        have huD : u ∈ D.support := huS.1
        have huD' : u ∈ Function.support (fun x : ℂ => D x) := by
          simpa [Function.locallyFinsuppWithin.support] using huD
        exact (Function.mem_support.1 huD')
      have hDu_pos : (1 : ℤ) ≤ D u := by
        have hDu0 : (0 : ℤ) ≤ D u := hD_nonneg u
        have hlt : (0 : ℤ) < D u := lt_of_le_of_ne hDu0 (Ne.symm hDu_ne)
        -- `0 + 1 ≤ D u` ↔ `0 < D u`
        simpa [zero_add] using (Int.add_one_le_iff.2 hlt)
      have hu_ne0 : u ≠ 0 := by
        intro hu0
        -- would force `D 0 = 0` since `f 0 ≠ 0`
        have : D 0 = 0 := by simpa [D] using hdiv0
        have : D u = 0 := by simpa [hu0] using this
        exact hDu_ne this
      have hu_le : ‖u‖ ≤ R / 2 := huS.2
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne0
      have htwo : (2 : ℝ) ≤ R * ‖u‖⁻¹ := by
        have hmul : (2 : ℝ) * ‖u‖ ≤ R := by nlinarith
        have : (2 : ℝ) ≤ R / ‖u‖ := (le_div_iff₀ hu_pos).2 hmul
        simpa [div_eq_mul_inv] using this
      have hlog_ge : Real.log 2 ≤ Real.log (R * ‖u‖⁻¹) :=
        Real.log_le_log (by positivity : (0 : ℝ) < 2) htwo
      have hlog_nonneg : 0 ≤ Real.log (R * ‖u‖⁻¹) := by
        have h1 : (1 : ℝ) ≤ R * ‖u‖⁻¹ := le_trans (by norm_num : (1 : ℝ) ≤ 2) htwo
        exact Real.log_nonneg h1
      -- combine: `(D u : ℝ) ≥ 1` and `log(R/‖u‖) ≥ log 2`
      have hDu_ge1 : (1 : ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDu_pos
      have hlog_ge' : (Real.log 2 : ℝ) ≤ (1 : ℝ) * Real.log (R * ‖u‖⁻¹) := by
        simpa [one_mul] using hlog_ge
      have := le_trans hlog_ge' (mul_le_mul_of_nonneg_right hDu_ge1 hlog_nonneg)
      simpa [one_mul, mul_assoc] using this
    -- The sum over the whole support dominates `log2 * card S`.
    have hcard_mul :
        (Real.log 2) * (hS_fin.toFinset.card : ℝ)
          ≤ ∑ u ∈ hS_fin.toFinset, (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
      -- each summand ≥ log2
      have h := mul_card_le_sum_of_forall_le (s := hS_fin.toFinset) (a := Real.log 2)
        (f := fun u => (D u : ℝ) * Real.log (R * ‖u‖⁻¹)) hterm_ge
      simpa [mul_comm] using h
    -- enlarge from `S` to the full support by monotonicity (all terms are nonnegative)
    have hnonneg : ∀ u ∈ hD_fin.toFinset, 0 ≤ (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
      intro u hu
      have hDu0 : (0 : ℤ) ≤ D u := hD_nonneg u
      have hDu0' : (0 : ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDu0
      have hlog0 : 0 ≤ Real.log (R * ‖u‖⁻¹) := by
        -- `u` is in the support of `D`, hence `u ∈ closedBall 0 R`, so `‖u‖ ≤ R`
        have huU : u ∈ closedBall (0 : ℂ) |R| := by
          have : u ∈ D.support := hD_fin.mem_toFinset.1 hu
          exact D.supportWithinDomain this
        have hu_le : ‖u‖ ≤ |R| := by simpa [Metric.mem_closedBall, dist_eq_norm] using huU
        by_cases hu0 : u = 0
        · subst hu0
          simp
        · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
          have hmul_ge : (1 : ℝ) ≤ R * ‖u‖⁻¹ := by
            have : (1 : ℝ) ≤ R / ‖u‖ := by
              have hu_le' : ‖u‖ ≤ R := by simpa [abs_of_pos hR] using hu_le
              have : (1 : ℝ) * ‖u‖ ≤ R := by simpa [one_mul] using hu_le'
              exact (le_div_iff₀ hu_pos).2 this
            simpa [div_eq_mul_inv] using this
          exact Real.log_nonneg hmul_ge
      exact mul_nonneg hDu0' hlog0
    have hsub : hS_fin.toFinset ⊆ hD_fin.toFinset := by
      intro u hu
      have : u ∈ S := by simpa [hS_fin.mem_toFinset] using hu
      exact hD_fin.mem_toFinset.2 this.1
    have hsum_le' :
        (∑ u ∈ hS_fin.toFinset, (D u : ℝ) * Real.log (R * ‖u‖⁻¹))
          ≤ ∑ u ∈ hD_fin.toFinset, (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
      have hnonneg' :
          ∀ u ∈ hD_fin.toFinset, u ∉ hS_fin.toFinset → 0 ≤ (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
        intro u hu _
        exact hnonneg u hu
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg'
    -- combine everything and rewrite `finsum`
    have : (Real.log 2) * (hS_fin.toFinset.card : ℝ)
        ≤ ∑ u ∈ hD_fin.toFinset, (D u : ℝ) * Real.log (R * ‖u‖⁻¹) :=
      le_trans hcard_mul hsum_le'
    simpa [hsum_eq] using this
  -- Now finish by dividing by `log 2`.
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hcard :
      (hS_fin.toFinset.card : ℝ) ≤ (Real.log (maxModulus f R) - Real.log ‖f 0‖) / Real.log 2 := by
    have h1 : (Real.log 2) * (hS_fin.toFinset.card : ℝ)
        ≤ Real.log (maxModulus f R) - Real.log ‖f 0‖ :=
      le_trans hsum_ge hsum_le
    -- divide by the positive constant `log 2`
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.2 hlog2_pos))
    -- rewrite `inv * (log2 * card) = card`
    -- and `inv * (rhs) = rhs / log2`
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hlog2_ne] using this
  have hcard' : ((S.ncard : ℝ)) ≤ (Real.log (maxModulus f R) - Real.log ‖f 0‖) / Real.log 2 := by
    simpa [Set.ncard_eq_toFinset_card S hS_fin] using hcard
  simpa [S] using hcard'
end Hadamard.ZeroCounting
