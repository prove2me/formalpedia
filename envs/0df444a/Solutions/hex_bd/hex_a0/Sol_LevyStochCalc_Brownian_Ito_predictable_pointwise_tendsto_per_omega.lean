-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.predictable_pointwise_tendsto_per_omega
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:28:28.279131+00:00
-- url     : https://prove2.me/submissions/cf5f2861-2041-43e7-962b-24b021e70773

import Definitions.hex_0f.hex_c9.Def_SourceProof_8feb53937f8655328c047b33

import Definitions.hex_e5.hex_30.Def_LevyStochCalc_Brownian_ItoDensityShiftedAverages_F001
import Definitions.hex_ab.hex_76.Def_LevyStochCalc_Brownian_ItoDensityShiftedAverages_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Almost-everywhere convergence of the dyadic averages

Lebesgue differentiation for a bounded jointly measurable integrand: the dyadic cell
averages, shifted and unshifted, converge to the integrand at almost every point of
`Ω × [0,T]`, and for the unshifted family the convergence also holds in `L²`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution     {T : ℝ} (hT : 0 < T)
    (g : Ω → ℝ → ℝ)
    (h_meas : Measurable (Function.uncurry g))
    (M : ℝ) (h_bound : ∀ ω s, |g ω s| ≤ M)
    (ω : Ω) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      Filter.Tendsto
        (fun n => (predictableDyadicSimple_brownian hT g h_meas M h_bound n).eval s ω)
        Filter.atTop (nhds (g ω s)) := by
  first
  | exact Prove2MeSourceProof.h_8feb53937f8655328c047b33
  | apply Prove2MeSourceProof.h_8feb53937f8655328c047b33 <;> assumption

