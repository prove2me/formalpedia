-- Prove2me | solution 1 for edist_nearestPt_le_add_dist
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:41:40.990688+00:00
-- url     : https://prove2.me/submissions/4cd1b91a-bcfd-4b2f-975c-e65caf9f0fd0

import Theorems.hex_fb.hex_32.Thm_ENNReal_div_le_one_of_le
import Theorems.hex_a6.hex_aa.Thm_ENNReal_div_pow
import Theorems.hex_3a.hex_70.Thm_ENNReal_le_one_div_iff
import Theorems.hex_8c.hex_cb.Thm_ENNReal_ofReal_one_div
import Theorems.hex_bc.hex_35.Thm_ENNReal_one_le_toReal
import Theorems.hex_6e.hex_37.Thm_ENNReal_rpow_iSup
import Theorems.hex_c2.hex_bb.Thm_ENNReal_sum_geometric_two_le
import Theorems.hex_a1.hex_9f.Thm_ENNReal_toReal_pos_of_one_le
import Theorems.hex_e8.hex_6e.Thm_Metric_IsCover_edist_nearestPt_le
import Theorems.hex_f5.hex_ac.Thm_edist_nearestPt_succ_le_two_mul
import Definitions.hex_f5.hex_03.Def_BrownianMotion_Continuity_Chaining_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Markus Himmel
-/

/-!
# Chaining

Given finite sets `C n` that cover a set `A` at scales `ε n`, chaining approximates a point
`x ∈ C k` successively by points of `C (k - 1)`, `C (k - 2)`, ..., `C 0`. Bounds on the increments
of a process along these chains give bounds on its suprema over `A`.

## Main definitions

* `Finset.nearestPt s x`: a point of the finite set `s` that is closest to `x`.
* `chainingSeq C x k n`: the approximation of `x` at level `n`. It is `x` for `k ≤ n`, and the
  nearest point in `C n` of the approximation at level `n + 1` for `n < k`.

## Main statements

* `edist_chainingSeq_le_sum`: if each `C i` is an `ε i`-cover of `A` contained in `A` and
  `x ∈ C k`, the distance between `x` and its approximation at level `m ≤ k` is at most
  `∑ i ∈ Finset.range (k - m), ε (m + i)`.
* `edist_chainingSeq_pow_two_le`: for the scales `ε₀ * 2⁻¹ ^ i`, the approximations at level
  `m` of `x ∈ C k` and `y ∈ C n` are at distance at most `edist x y + ε₀ * 4 * 2⁻¹ ^ m`.
* `iSup_edist_le_iSup_edist_chainingSeq`: the supremum of `edist (X s) (X t)` over the pairs of
  points of `C k` at distance at most `δ` is bounded by the same supremum for their approximations
  at level `m`, plus twice the supremum of `edist (X s) (X (chainingSeq C s k m))`.

## References

* [R. Vershynin, *High-dimensional probability*, Chapter 8][vershynin2018high]
* [M. Talagrand, *Upper and lower bounds for stochastic processes*][talagrand2014]
-/


open Metric
open scoped ENNReal NNReal

variable {E : Type*}

namespace Finset

section EDist

variable [EDist E] {s : Finset E} {x y : E}

end EDist

end Finset



variable [PseudoEMetricSpace E] {x y : E} {A : Set E} {C C₁ C₂ : Finset E} {ε ε₁ ε₂ : ℝ≥0}

theorem solution (hC : IsCover ε A C) (hxA : x ∈ A) (hyA : y ∈ A) :
    edist (C.nearestPt x) (C.nearestPt y) ≤ 2 * ε + edist x y := by
  calc edist (C.nearestPt x) (C.nearestPt y)
    ≤ edist (C.nearestPt x) y + edist y (C.nearestPt y) := edist_triangle _ _ _
  _ ≤ edist (C.nearestPt x) x + edist x y + edist y (C.nearestPt y) :=
        add_le_add (edist_triangle _ _ _) le_rfl
  _ = edist (C.nearestPt x) x + edist y (C.nearestPt y) + edist x y := by abel
  _ ≤ 2 * ε + edist x y := by
        rw [two_mul]
        refine add_le_add (add_le_add ?_ (hC.edist_nearestPt_le hyA)) le_rfl
        exact (edist_comm _ _).trans_le (hC.edist_nearestPt_le hxA)
