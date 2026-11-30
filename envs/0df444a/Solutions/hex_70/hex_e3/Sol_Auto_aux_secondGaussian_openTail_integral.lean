-- Prove2me | solution 1 for Auto.aux_secondGaussian_openTail_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:01:40.29725+00:00
-- url     : https://prove2.me/submissions/a4987732-1e4e-4de6-b9f1-2ca5a4749ed0

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    (∫ x : ℝ, if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0) = 4 := by
  let f : ℝ → ℝ := fun r => if (1 / 2 : ℝ) < r then r ^ (-2 : ℝ) else 0
  have hpos : (∫ x : ℝ in Set.Ioi (1 / 2 : ℝ), x ^ (-2 : ℝ)) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : 0 < (1 / 2 : ℝ))]
    norm_num
  have hpos' : (∫ x : ℝ in Set.Ioi (0 : ℝ), f x) = 2 := by
    calc
      (∫ x : ℝ in Set.Ioi (0 : ℝ), f x) =
          ∫ x : ℝ in Set.Ioi (0 : ℝ) ∩ Set.Ioi (1 / 2 : ℝ), x ^ (-2 : ℝ) := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Ioi]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp only [f, Set.mem_Ioi, Set.indicator_apply]
      _ = ∫ x : ℝ in Set.Ioi (1 / 2 : ℝ), x ^ (-2 : ℝ) := by
        congr 2
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi]
        constructor
        · exact fun hx => hx.2
        · intro hx
          constructor <;> linarith
      _ = 2 := hpos
  have hrewrite : (∫ x : ℝ, if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0) =
      ∫ x : ℝ, f |x| := by
    congr with x
  rw [hrewrite]
  rw [integral_comp_abs, hpos']
  norm_num
end Auto
