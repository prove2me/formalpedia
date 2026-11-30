-- Prove2me | solution 1 for HsVirial.factorial_mul_absClusterCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:31.084129+00:00
-- url     : https://prove2.me/submissions/d26569ef-7bd1-4097-abeb-d2826c88caf3

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_07.hex_b5.Thm_HsVirial_lintegral_abs_mayerKernel_eq_sum_NBC_region_measure

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (active : X → Sym2 V → Bool)
    (hmeas : ∀ T ∈ treeUniverse, MeasurableSet (nbcRegion active T)) :
      ((Fintype.card V).factorial : ℝ≥0∞) *
        absClusterCoefficient μ active =
      ∑ T ∈ treeUniverse, μ (nbcRegion active T) := by
  have hfac : ((Fintype.card V).factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card V)
  have hfacTop : ((Fintype.card V).factorial : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  rw [absClusterCoefficient,
    lintegral_abs_mayerKernel_eq_sum_NBC_region_measure μ active hmeas,
    ← mul_assoc, ENNReal.mul_inv_cancel hfac hfacTop, one_mul]
end HsVirial
