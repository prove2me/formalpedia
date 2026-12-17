-- Prove2me | solution 1 for Young.Hybrid.differentiableAt_zetaTail
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:51.454326+00:00
-- url     : https://prove2.me/submissions/b3c8aef3-c931-41b6-a99f-3a5f6b1a784f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/



/-! ### The local factor `e_p(s)` -/





















/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/



















/-! ### The coefficients and the finite correction factors -/









































/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set





theorem measurable_fractTail : Measurable fractTail :=
  (Complex.measurable_ofReal.comp measurable_fract).indicator measurableSet_Ioi

theorem norm_fractTail_le (t : ℝ) : ‖fractTail t‖ ≤ 1 := by
  unfold fractTail
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem ht, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · rw [indicator_of_notMem ht, norm_zero]; norm_num

















end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Set

/-- **`G` is holomorphic on `Re s > 0`.** -/
theorem solution {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ zetaTail s := by
  have hloc : LocallyIntegrable fractTail := fun x ↦ ⟨Ioo (x - 1) (x + 1),
    Ioo_mem_nhds (by linarith) (by linarith),
    IntegrableOn.of_bound (by simp) measurable_fractTail.aestronglyMeasurable 1
      (Eventually.of_forall norm_fractTail_le)⟩
  have hM : DifferentiableAt ℂ (mellin fractTail) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1)
      (hloc.locallyIntegrableOn _) ?_ (by simp; linarith) ?_ (by simp)
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
      exact norm_fractTail_le t
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have : fractTail t = 0 := by
        unfold fractTail
        exact indicator_of_notMem (fun h ↦ absurd (Set.mem_Ioi.1 h) (not_lt.2 ht.2.le)) _
      rw [this, norm_zero]
      positivity
  exact hM.comp s differentiableAt_id.neg
