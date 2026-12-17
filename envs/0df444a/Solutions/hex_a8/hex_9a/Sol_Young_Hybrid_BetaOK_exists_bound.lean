-- Prove2me | solution 1 for Young.Hybrid.BetaOK.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:23.28537+00:00
-- url     : https://prove2.me/submissions/34e5b749-a938-4dd1-92a7-c07210730a67

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

set_option maxHeartbeats 10000000

/-!
# Localizing a bilinear bound to `t`-blocks (Theorem 1.5, stage E2)

If `K(j₁, t₁, j₂, t₂) = 0` for `|t₁ - t₂| > 2T'`, then a bilinear bound for coefficients supported
on blocks `[(m-1)T', (m+1)T']` with `|m₁ - m₂| ≤ 4` gives one for all coefficients, with a factor 9
(`bilBound_of_blocks`). The blocks come from the hat functions `hat T' m`, which form a partition of
unity.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

















variable {ι ι₁ ι₂ : Type*}



variable {J₁ : Finset ι₁} {J₂ : Finset ι₂}



















end Young.Hybrid



set_option maxHeartbeats 10000000
open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}

/-- Compactly supported coefficients vanish outside a common interval. -/
theorem solution {β : ι → ℝ → ℂ} (h : BetaOK β) (J : Finset ι) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j ∈ J, ∀ t, R < |t| → β j t = 0 := by
  classical
  have hj : ∀ j, ∃ R : ℝ, 0 ≤ R ∧ ∀ t, R < |t| → β j t = 0 := by
    intro j
    obtain ⟨R, hR⟩ := (h j).2.isCompact.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ?_⟩
    have := hR hm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_max_left R 0]
  choose R hR0 hR using hj
  refine ⟨∑ j ∈ J, R j, sum_nonneg fun j _ ↦ hR0 j, fun j hjJ t ht ↦ hR j t ?_⟩
  have : R j ≤ ∑ j ∈ J, R j := single_le_sum (fun j _ ↦ hR0 j) hjJ
  linarith
