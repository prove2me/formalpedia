-- Prove2me | solution 3 for AvramDividend.Classical.zero_reflectedSupValue_eq_barrierValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-27T15:33:34.536523+00:00
-- url     : https://prove2.me/submissions/d6de330d-a090-4883-b983-00267aabfa48

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Theorems.hex_fd.hex_11.Thm_AvramDividend_Classical_barrier_zero_boundary_value_package_of_unbounded_ae_negative_near_zero
import Theorems.hex_b2.hex_e6.Thm_AvramDividend_Classical_ae_negative_near_zero_of_ae_rogozin_negative_slopes
import Theorems.hex_45.hex_02.Thm_AvramDividend_Classical_ae_rogozin_negative_slopes_of_unbounded_variation
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue
import Theorems.hex_cd.hex_18.Thm_AvramDividend_Classical_zero_reflectedSupValue_bv_finite_activity
import Theorems.hex_ff.hex_75.Thm_AvramDividend_Classical_ae_early_downward_jumps_of_infinite_negative_activity
import Theorems.hex_92.hex_28.Thm_AvramDividend_Classical_zero_reflectedSupValue_of_ae_early_downward_jumps_and_deriv_top
import Theorems.hex_08.hex_93.Thm_AvramDividend_Classical_scale_derivZeroPlus_top_of_bv_infinite_negative_activity
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set Filter
open scoped NNReal ENNReal

-- Target b83a725b (Open): zero_reflectedSupValue_eq_barrierValue.
-- ProofCheckpoint: MATHEMATICAL_DECOMPOSITION.
-- Reuses SKETCH_ACCEPTED 17061 (c292) middle derivation, retargeted:
-- c292 reduces to this goal via Proved 11b589b7, so this file proves the
-- shared barrierSupValue equation directly. BV finite via Proved cd185c75;
-- BV infinite via Open ff758fb4 + Proved 0893ca6f + Proved 9228cae3;
-- ¬BV via Open 4502f364 + Proved b2e617e8 + Proved fd11e610 (.2).
-- SKETCH-shaped (Open 4502f364 + Open ff758fb4 deps, remote-decided).
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    barrierSupValue X 0 q = ENNReal.ofReal (barrierValue W 0 0) := by
  have hDiv : dividendValue X q 0 (barrierStrategy X 0 0)
      = barrierSupValue X 0 q :=
    AvramDividend.Classical.barrierValue_self_eq_barrierSupValue X q 0
  by_cases hbv : X.BoundedVariation
  · by_cases hFinite : X.ν (Iio (0 : ℝ)) < ⊤
    · exact AvramDividend.Classical.zero_reflectedSupValue_bv_finite_activity
        X hX q hq W hW hbv hFinite
    · have hInfinite : ¬ X.ν (Iio (0 : ℝ)) < ⊤ := hFinite
      have hder : derivZeroPlus W = ⊤ :=
        AvramDividend.Classical.scale_derivZeroPlus_top_of_bv_infinite_negative_activity
          X hX q hq W hW hbv hInfinite
      have hJumps : ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
          ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧
            ∃ l : ℝ, Tendsto (fun s : ℝ≥0 => X.X s ω)
              (nhdsWithin t (Iio t)) (nhds l) ∧ X.X t ω < l :=
        AvramDividend.Classical.ae_early_downward_jumps_of_infinite_negative_activity
          X hInfinite
      exact AvramDividend.Classical.zero_reflectedSupValue_of_ae_early_downward_jumps_and_deriv_top
        X q W hJumps hder
  · have hnbv : ¬ X.BoundedVariation := hbv
    have hRog : ∀ᵐ ω ∂P, ∀ C : ℝ,
        ∃ᶠ t in nhdsWithin (0 : ℝ≥0) (Ioi 0),
          X.X t ω < C * (t : ℝ) :=
      AvramDividend.Classical.ae_rogozin_negative_slopes_of_unbounded_variation
        X hnbv
    have hNear : ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
        ∃ t : ℝ≥0, t < ε ∧ X.X t ω < 0 :=
      AvramDividend.Classical.ae_negative_near_zero_of_ae_rogozin_negative_slopes
        X hRog
    have hpack :=
      AvramDividend.Classical.barrier_zero_boundary_value_package_of_unbounded_ae_negative_near_zero
        X hX q hq W hW hnbv hNear
    exact hDiv.symm.trans hpack.2
