-- Prove2me | solution 1 for Auto.aux_sinc_standard_factors_tendstoUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:11.09613+00:00
-- url     : https://prove2.me/submissions/4ffb7306-7a9c-48bd-95ec-2a3e5706535a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_cc.hex_ef.Thm_Auto_aux_sinc_standard_factors_hasProdUniformlyOn

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) => ∏ i ∈ Finset.range n,
        Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
      (fun x => ∏' i, Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
      atTop (Set.Icc (-R) R) := by
  exact (aux_sinc_standard_factors_hasProdUniformlyOn R hR).tendstoUniformlyOn_finsetRange
end Auto
