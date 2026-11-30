-- Prove2me | solution 1 for Auto.aux_standardBumpFinite_tendsto_sincProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:12:48.131128+00:00
-- url     : https://prove2.me/submissions/6d0a06af-c9a0-4354-a541-eecd6138cafa

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b4.hex_a8.Thm_Auto_aux_standardBumpFinite_eq_sincProduct
public import Theorems.hex_7e.hex_62.Thm_Auto_aux_sinc_standard_factors_tendstoUniformlyOn

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    Tendsto
      (fun n : ℕ => standardBumpFinite n x)
      atTop
      (nhds (aux_intervalIndicatorFourier (3 / 4) x *
        ∏' (i : ℕ), Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))) := by
  have hx : x ∈ Set.Icc (-|x|) |x| := ⟨neg_abs_le x, le_abs_self x⟩
  have hprod :=
    (aux_sinc_standard_factors_tendstoUniformlyOn |x| (abs_nonneg x)).tendsto_at hx
  have hmul : Continuous (fun z : ℝ =>
      aux_intervalIndicatorFourier (3 / 4) x * z) :=
    continuous_const.mul continuous_id
  have hfinite :
      (fun n : ℕ => standardBumpFinite n x) =
      (fun n : ℕ => aux_intervalIndicatorFourier (3 / 4) x *
        ∏ i ∈ Finset.range n,
          Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)) := by
    funext n
    exact aux_standardBumpFinite_eq_sincProduct n x
  rw [hfinite]
  change Tendsto
    ((fun z : ℝ => aux_intervalIndicatorFourier (3 / 4) x * z) ∘
      fun n : ℕ => ∏ i ∈ Finset.range n,
        Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
    atTop _
  exact (hmul.tendsto _).comp hprod
end Auto
