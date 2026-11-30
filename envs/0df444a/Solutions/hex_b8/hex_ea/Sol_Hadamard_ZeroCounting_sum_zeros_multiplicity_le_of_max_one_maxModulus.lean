-- Prove2me | solution 1 for Hadamard.ZeroCounting.sum_zeros_multiplicity_le_of_max_one_maxModulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:04:50.79288+00:00
-- url     : https://prove2.me/submissions/027eeafa-44d2-4c85-8333-6a647f731ed8

import Mathlib.Analysis.Complex.JensenFormula
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_11.hex_8d.Thm_Hadamard_norm_le_maxModulus_on_circle
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
open Hadamard
open Hadamard.ZeroCounting
open Metric MeromorphicOn
namespace Hadamard.ZeroCounting
theorem _root_.solution (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf_entire : Differentiable ℂ f) (hf0 : f 0 ≠ 0) :
    (∑ᶠ u : ℂ,
        if ‖u‖ ≤ R / 2 then
          ((MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u : ℤ) : ℝ)
        else 0)
      ≤ (Real.log (max 1 (maxModulus f R)) - Real.log ‖f 0‖) / Real.log 2 := by
  classical
  -- Setup Jensen on `closedBall 0 R`.
  have hmer : MeromorphicOn f (closedBall (0 : ℂ) |R|) := fun z _ =>
    (hf_entire.analyticAt z).meromorphicAt
  have hCB0 : (0 : ℂ) ∈ closedBall (0 : ℂ) |R| := by
    simp [Metric.mem_closedBall, abs_nonneg R]
  have htrailing : meromorphicTrailingCoeffAt f 0 = f 0 := by
    simpa using (hf_entire.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero hf0
  have hdiv0 : MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) 0 = 0 := by
    have horder0 : analyticOrderAt f 0 = 0 :=
      (hf_entire.analyticAt 0).analyticOrderAt_eq_zero.2 hf0
    have hmerOrder0 : meromorphicOrderAt f 0 = 0 := by
      simpa [horder0] using (hf_entire.analyticAt 0).meromorphicOrderAt_eq
    simp [MeromorphicOn.divisor_apply hmer hCB0, hmerOrder0]
  -- Jensen formula at the origin.
  have hjensen :
      Real.circleAverage (Real.log ‖f ·‖) 0 R =
        (∑ᶠ u, MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u * Real.log (R * ‖u‖⁻¹)) +
          Real.log ‖f 0‖ := by
    have :=
      MeromorphicOn.circleAverage_log_norm (c := (0 : ℂ)) (R := R) (f := f) (by exact hR.ne') hmer
    simpa [hdiv0, htrailing, norm_sub_rev, add_assoc, add_left_comm, add_comm, sub_eq_add_neg]
      using this
  -- Upper-bound the circle average by `log (max 1 (maxModulus f R))`.
  have hCircleInt : CircleIntegrable (Real.log ‖f ·‖) 0 R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) |R| := Metric.sphere_subset_closedBall hz
    exact hmer z hz'
  have havg_le :
      Real.circleAverage (Real.log ‖f ·‖) 0 R ≤ Real.log (max 1 (maxModulus f R)) := by
    refine
      Real.circleAverage_mono_on_of_le_circle (c := (0 : ℂ)) (R := R)
        (f := fun z => Real.log ‖f z‖) (a := Real.log (max 1 (maxModulus f R))) hCircleInt ?_
    intro z hz
    have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos hR] using hz
    have hnorm : ‖f z‖ ≤ maxModulus f R := norm_le_maxModulus_on_circle f hf_entire.continuous hzR
    have hnorm' : ‖f z‖ ≤ max 1 (maxModulus f R) := le_trans hnorm (le_max_right _ _)
    by_cases hfz : f z = 0
    · have hlogM_nonneg : 0 ≤ Real.log (max 1 (maxModulus f R)) :=
        Real.log_nonneg (le_max_left _ _)
      simpa [hfz] using hlogM_nonneg
    · have hpos : 0 < ‖f z‖ := norm_pos_iff.2 hfz
      exact Real.log_le_log hpos hnorm'
  -- Convert Jensen + `havg_le` into an upper bound on the finsum.
  have hsum_le :
      (∑ᶠ u, MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) u * Real.log (R * ‖u‖⁻¹))
        ≤ Real.log (max 1 (maxModulus f R)) - Real.log ‖f 0‖ := by
    have := sub_le_sub_right havg_le (Real.log ‖f 0‖)
    simpa [hjensen, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  -- Lower-bound the same finsum by `log 2 * (sum of divisor weights in ‖u‖ ≤ R/2)`.
  let D : Function.locallyFinsuppWithin (closedBall (0 : ℂ) |R|) ℤ :=
    MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|)
  have hD_fin : (D.support : Set ℂ).Finite :=
    D.finiteSupport (isCompact_closedBall (0 : ℂ) |R|)
  have hD_nonneg : 0 ≤ D := by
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
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hsum_ge :
      (Real.log 2) * (∑ u ∈ hS_fin.toFinset, ((D u : ℤ) : ℝ))
        ≤ (∑ᶠ u, D u * Real.log (R * ‖u‖⁻¹)) := by
    -- Expand the finsum as a finite sum over the support.
    have hsupp :
        (Function.support fun u => (D u : ℝ) * Real.log (R * ‖u‖⁻¹)) ⊆ hD_fin.toFinset := by
      intro u hu
      have ht_ne : (D u : ℝ) * Real.log (R * ‖u‖⁻¹) ≠ 0 := (Function.mem_support.1 hu)
      have hDu : D u ≠ 0 := by
        intro hDu0
        apply ht_ne
        simp [hDu0]
      have huD : u ∈ D.support := by
        have : u ∈ Function.support (fun x : ℂ => D x) := (Function.mem_support.2 hDu)
        simpa [Function.locallyFinsuppWithin.support] using this
      exact hD_fin.mem_toFinset.2 huD
    have hsum_eq :
        (∑ᶠ u, D u * Real.log (R * ‖u‖⁻¹)) =
          ∑ u ∈ hD_fin.toFinset, (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
      classical
      simpa using finsum_eq_sum_of_support_subset
        (f := fun u : ℂ => (D u : ℝ) * Real.log (R * ‖u‖⁻¹))
        (s := hD_fin.toFinset) hsupp
    -- For `u ∈ S`, we have `log 2 ≤ log (R/‖u‖)`.
    have hlog_ge :
        ∀ u, u ∈ hS_fin.toFinset → Real.log 2 ≤ Real.log (R * ‖u‖⁻¹) := by
      intro u hu
      have huS : u ∈ S := hS_fin.mem_toFinset.1 hu
      have hu_ne0 : u ≠ 0 := by
        intro hu0
        have : D 0 = 0 := by simpa [D] using hdiv0
        have : D u = 0 := by simpa [hu0] using this
        have huD : u ∈ D.support := huS.1
        have huD' : u ∈ Function.support (fun x : ℂ => D x) := by
          simpa [Function.locallyFinsuppWithin.support] using huD
        exact (Function.mem_support.1 huD') this
      have hu_le : ‖u‖ ≤ R / 2 := huS.2
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne0
      have htwo : (2 : ℝ) ≤ R * ‖u‖⁻¹ := by
        have hmul : (2 : ℝ) * ‖u‖ ≤ R := by nlinarith
        have : (2 : ℝ) ≤ R / ‖u‖ := (le_div_iff₀ hu_pos).2 hmul
        simpa [div_eq_mul_inv] using this
      exact Real.log_le_log (by positivity : (0 : ℝ) < 2) htwo
    -- Now sum the pointwise inequality `log2 * D u ≤ D u * log(...)` over `S`.
    have hS_term :
        (Real.log 2) * (∑ u ∈ hS_fin.toFinset, ((D u : ℤ) : ℝ))
          ≤ ∑ u ∈ hS_fin.toFinset, (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
      -- Rewrite the LHS as a sum.
      have hmul_sum :
          (Real.log 2) * (∑ u ∈ hS_fin.toFinset, ((D u : ℤ) : ℝ)) =
            ∑ u ∈ hS_fin.toFinset, (Real.log 2) * ((D u : ℤ) : ℝ) := by
        simp [Finset.mul_sum]
      rw [hmul_sum]
      refine Finset.sum_le_sum ?_
      intro u hu
      have hDu0 : (0 : ℤ) ≤ D u := hD_nonneg u
      have hDu0' : (0 : ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDu0
      have hlog_nonneg : 0 ≤ Real.log (R * ‖u‖⁻¹) :=
        le_trans (le_of_lt hlog2_pos) (hlog_ge u hu)
      have hle : (Real.log 2) ≤ Real.log (R * ‖u‖⁻¹) := hlog_ge u hu
      -- Multiply by the nonnegative weight `(D u : ℝ)`.
      have := mul_le_mul_of_nonneg_left hle hDu0'
      -- Coerce `(D u : ℤ)` to `ℝ` consistently.
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    -- Enlarge from `S` to the full support finset (all terms are nonnegative).
    have hnonneg : ∀ u ∈ hD_fin.toFinset, 0 ≤ (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
      intro u hu
      have hDu0 : (0 : ℤ) ≤ D u := hD_nonneg u
      have hDu0' : (0 : ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDu0
      have hlog0 : 0 ≤ Real.log (R * ‖u‖⁻¹) := by
        -- `u` is in the support of `D`, hence `u ∈ closedBall 0 R`, so `‖u‖ ≤ R`.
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
    have :
        (Real.log 2) * (∑ u ∈ hS_fin.toFinset, ((D u : ℤ) : ℝ))
          ≤ ∑ u ∈ hD_fin.toFinset, (D u : ℝ) * Real.log (R * ‖u‖⁻¹) :=
      le_trans hS_term hsum_le'
    simpa [hsum_eq] using this
  -- Divide by `log 2`.
  have hweight :
      (∑ u ∈ hS_fin.toFinset, ((D u : ℤ) : ℝ))
        ≤ (Real.log (max 1 (maxModulus f R)) - Real.log ‖f 0‖) / Real.log 2 := by
    have h1 :
        (Real.log 2) * (∑ u ∈ hS_fin.toFinset, ((D u : ℤ) : ℝ))
          ≤ Real.log (max 1 (maxModulus f R)) - Real.log ‖f 0‖ :=
      le_trans hsum_ge hsum_le
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.2 hlog2_pos))
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hlog2_ne] using this
  -- Unfold the set definition in the statement.
  -- Rewrite the LHS as a `finsum` cutoff.
  have h_finsum :
      (∑ᶠ u : ℂ, if ‖u‖ ≤ R / 2 then ((D u : ℤ) : ℝ) else 0) =
        ∑ u ∈ hS_fin.toFinset, ((D u : ℤ) : ℝ) := by
    -- The support is contained in `S`.
    have hsupp :
        Function.support (fun u : ℂ => if ‖u‖ ≤ R / 2 then ((D u : ℤ) : ℝ) else 0)
          ⊆ hS_fin.toFinset := by
      intro u hu
      have hu_ne : (if ‖u‖ ≤ R / 2 then ((D u : ℤ) : ℝ) else 0) ≠ 0 :=
        Function.mem_support.1 hu
      have hu_le : ‖u‖ ≤ R / 2 := by
        by_contra hle
        apply hu_ne
        simp [hle]
      have hDu : D u ≠ 0 := by
        intro hDu0
        apply hu_ne
        simp [hu_le, hDu0]
      have huS : u ∈ S := by
        refine ⟨?_, hu_le⟩
        have : u ∈ Function.support (fun x : ℂ => D x) := Function.mem_support.2 hDu
        simpa [Function.locallyFinsuppWithin.support] using this
      exact hS_fin.mem_toFinset.2 huS
    have :=
      (finsum_eq_sum_of_support_subset
        (f := fun u : ℂ => if ‖u‖ ≤ R / 2 then ((D u : ℤ) : ℝ) else 0)
        (s := hS_fin.toFinset) hsupp)
    -- Now simplify the `if` on the RHS using membership in `S`.
    have hsum_if :
        (∑ u ∈ hS_fin.toFinset, if ‖u‖ ≤ R / 2 then ((D u : ℤ) : ℝ) else 0) =
          ∑ u ∈ hS_fin.toFinset, ((D u : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      have huS : u ∈ S := hS_fin.mem_toFinset.1 hu
      have hu_le : ‖u‖ ≤ R / 2 := huS.2
      simp [hu_le]
    simpa [hsum_if] using this
  -- Now finish by rewriting both sides to the theorem statement.
  have hweight' :
      (∑ᶠ u : ℂ, if ‖u‖ ≤ R / 2 then ((D u : ℤ) : ℝ) else 0)
        ≤ (Real.log (max 1 (maxModulus f R)) - Real.log ‖f 0‖) / Real.log 2 := by
    simpa [h_finsum] using hweight
  simpa [D] using hweight'
end Hadamard.ZeroCounting
