-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result8_6_bounded_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T23:54:38.549183+00:00
-- url     : https://prove2.me/submissions/d4652f57-c2ad-4952-95f0-6444c5ba52f9

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_94.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_bv
import Theorems.hex_f0.hex_b1.Thm_Kyprianou_Ch08_StageB_source_scale_origin_discount_invariant
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

open Kyprianou.Ch08
open Kyprianou.Ch08.StageB

/-- Kyprianou (2006), Chapter 8 Lemma 8.6, bounded-variation half (corrected drift sign).

    This is the repair twin of `Kyprianou.Ch08.StageB.source_result8_6_bounded`, which was
    **disproved** on the platform because it used the uncorrected drift-sign convention
    `bvDrift D.triplet.drift D.triplet.levyMeasure` instead of the physical drift
    `bvDrift (-D.triplet.drift) D.triplet.levyMeasure`.

    The statement is assembled from two results already **Proved** on the platform:

    * `source_result8_6_zero_discount_v3_bv` gives, in the bounded-variation regime,
      `0 < bvDrift (-D.triplet.drift) D.triplet.levyMeasure` and
      `W 0 0 = (bvDrift (-D.triplet.drift) D.triplet.levyMeasure)⁻¹`;
    * `source_scale_origin_discount_invariant` gives `W q 0 = W 0 0` for every `q ≥ 0`,
      so the zero-discount origin value governs the whole family.

    Hence for every nonnegative discount `q` the scale origin takes the value
    `d⁻¹`, where `d` is the corrected (physical) drift of the bounded-variation triplet. -/
theorem solution :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ q : ℝ, 0 ≤ q →
        (HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure →
          0 < bvDrift (-D.triplet.drift) D.triplet.levyMeasure ∧
          W q 0 = (bvDrift (-D.triplet.drift) D.triplet.levyMeasure)⁻¹) := by
  intro Ω mΩ P hP D ψ W hψ hW q hq
  intro hbv
  obtain ⟨hpos, hval⟩ :=
    source_result8_6_zero_discount_v3_bv Ω P D ψ W hψ hW hbv
  have hinv : W q 0 = W 0 0 :=
    source_scale_origin_discount_invariant ψ W hW q hq
  refine ⟨hpos, ?_⟩
  rw [hinv]
  exact hval
