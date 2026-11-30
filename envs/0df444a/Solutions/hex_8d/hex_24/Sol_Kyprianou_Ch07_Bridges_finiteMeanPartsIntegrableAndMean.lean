-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.finiteMeanPartsIntegrableAndMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:27:33.940105+00:00
-- url     : https://prove2.me/submissions/ea1eeccd-796e-403e-9aad-f4c13f7426db

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (X : NNReal → Omega → Real) (hm : Measurable (X 1))
    (hp : Kyprianou.Ch07.positiveMeanPart P X < ⊤)
    (hn : Kyprianou.Ch07.negativeMeanPart P X < ⊤) :
    Integrable (fun w => |X 1 w|) P ∧
    (∫ w, X 1 w ∂P) =
      (Kyprianou.Ch07.positiveMeanPart P X).toReal -
      (Kyprianou.Ch07.negativeMeanPart P X).toReal := by
  have he (w : Omega) : ENNReal.ofReal |X 1 w| =
      ENNReal.ofReal (X 1 w) + ENNReal.ofReal (-X 1 w) := by
    by_cases h : 0 ≤ X 1 w
    · rw [abs_of_nonneg h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),add_zero]
    · rw [abs_of_nonpos (le_of_not_ge h),ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),zero_add]
  have hi : Integrable (fun w => |X 1 w|) P := by
    refine ⟨hm.abs.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => abs_nonneg (X 1 w))]
    simp_rw [he]
    rw [lintegral_add_left hm.ennreal_ofReal]
    exact ENNReal.add_lt_top.mpr ⟨hp,hn⟩
  have hiX : Integrable (X 1) P := by
    apply hi.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs]
  exact ⟨hi,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hiX⟩
