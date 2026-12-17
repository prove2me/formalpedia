-- Prove2me | solution 1 for Young.Hybrid.exists_yWeight
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:56:48.546368+00:00
-- url     : https://prove2.me/submissions/798937bb-b51b-4866-b3ae-e5d021a91f56

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The smoothed form of `Δ₂` (start of Young's Section 5.2)

Young majorizes `Δ₂` by the smooth sum

`S = ∫ w(|t|/T) ∑_q w(q/Q) ∑*_{ψ mod qk} (qk/φ(qk)) |∑ α_{a,b} ψ(a) \bar ψ(b) (a/b)^{it}|² dt`,

with `w` smooth, `w ≥ 1` on `[1/2, 1]` and `w = 0` outside `(1/4, 2)`. A weight exists
(`exists_yWeight`, from Mathlib's smooth bump functions), and `youngSum2 ≤ smoothSum`
(`youngSum2_le_smoothSum`), so bounds for `S` give bounds for `Δ₂`.

We put `|t|` in `w(|t|/T)` so that both signs of `t` are covered, matching the dyadic range
`T/2 ≤ |t| ≤ T` of our norms.
-/

open Finset MeasureTheory

namespace Young.Hybrid































end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

theorem solution : Nonempty YWeight := by
  let f : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨f, f.contDiff, fun x ↦ f.nonneg, fun x hx1 hx2 ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [f.one_of_mem_closedBall]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    show -(1 / 4 : ℝ) ≤ x - 3 / 4 ∧ x - 3 / 4 ≤ 1 / 4
    constructor <;> linarith
  · have : x ∈ Function.support f := hx
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at this
    have h : -(1 / 2 : ℝ) < x - 3 / 4 ∧ x - 3 / 4 < 1 / 2 := this
    constructor <;> linarith [h.1, h.2]
