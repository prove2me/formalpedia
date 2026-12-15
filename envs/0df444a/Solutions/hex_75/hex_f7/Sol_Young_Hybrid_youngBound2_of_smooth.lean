-- Prove2me | solution 1 for Young.Hybrid.youngBound2_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:44:31.349435+00:00
-- url     : https://prove2.me/submissions/ad1471f1-5a90-4a2f-b31b-33c4b2d8f212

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
import Theorems.hex_e1.hex_90.Thm_Young_Hybrid_youngSum2_le_smoothSum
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

/-- A bound for the smooth sum bounds `Δ₂`. -/
theorem solution (w : YWeight) {Q T N D : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (h : ∀ α : ℕ × ℕ → ℂ, smoothSum w Q k T N α ≤ D * ∑ p ∈ pairs N, ‖α p‖ ^ 2) :
    YoungBound2 Q k T N D :=
  fun α ↦ (youngSum2_le_smoothSum w hk hT α).trans (h α)
