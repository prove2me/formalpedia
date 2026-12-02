-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.abs_integral_distance_of_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:56.687837+00:00
-- url     : https://prove2.me/submissions/6cf74414-047b-48a6-bae7-4966d88848b2

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Theorems.hex_60.hex_05.Thm_UnitaryProducts_Dressed_integral_affine
public import Theorems.hex_b9.hex_4d.Thm_UnitaryProducts_integral_affine


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open Set Real MeasureTheory
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution {a b c : ℝ}
    (hc : c ≤ min a b ∨ max a b ≤ c) :
    |(∫ u in a..b, |u - c|)| = (|a - c| + |b - c|) * |b - a| / 2 := by
  have he : |(∫ u in a..b, |u - c|)| = |(∫ u in a..b, u - c)| := by
    rcases hc with hc | hc
    · exact congrArg abs (intervalIntegral.integral_congr fun u hu ↦
        abs_of_nonneg (sub_nonneg.mpr (hc.trans hu.1)))
    · rw [← abs_neg (∫ u in a..b, u - c), ← intervalIntegral.integral_neg]
      exact congrArg abs (intervalIntegral.integral_congr fun u hu ↦
        abs_of_nonpos (sub_nonpos.mpr (hu.2.trans hc)))
  have habs : |(a - c) + (b - c)| = |a - c| + |b - c| := by
    apply (abs_add_eq_add_abs_iff _ _).2
    rcases hc with hc | hc
    · exact Or.inl ⟨sub_nonneg.mpr (hc.trans (min_le_left _ _)),
        sub_nonneg.mpr (hc.trans (min_le_right _ _))⟩
    · exact Or.inr ⟨sub_nonpos.mpr ((le_max_left _ _).trans hc),
        sub_nonpos.mpr ((le_max_right _ _).trans hc)⟩
  rw [he, show (∫ u in a..b, u - c) = ((b-c)^2/2-(a-c)^2/2) from
    by simpa only [mul_one] using Dressed.integral_affine a b c 1,
    show (b-c)^2/2-(a-c)^2/2 = ((a-c)+(b-c))*(b-a)/2 by ring,
    abs_div, abs_mul, habs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
end UnitaryProducts.Paper.UnitStepsProse
