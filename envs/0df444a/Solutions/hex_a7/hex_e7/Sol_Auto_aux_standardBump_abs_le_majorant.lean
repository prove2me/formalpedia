-- Prove2me | solution 1 for Auto.aux_standardBump_abs_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:44:40.397654+00:00
-- url     : https://prove2.me/submissions/a097e5fb-48a6-41bf-b741-29fcdbe1181d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_40.hex_0e.Thm_Auto_aux_standardBumpFinite_succ_abs_le_majorant
public import Theorems.hex_ed.hex_e5.Thm_Auto_aux_standardBumpFinite_tendsto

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
    |standardBump x| ≤ 12 * (1 + x ^ 2)⁻¹ := by
  have hlim := (Filter.tendsto_add_atTop_iff_nat 1).2
    (aux_standardBumpFinite_tendsto x)
  have habs : Tendsto (fun n : ℕ => |standardBumpFinite (n + 1) x|)
      atTop (nhds |standardBump x|) := by
    simpa only [Real.norm_eq_abs] using hlim.norm
  exact le_of_tendsto' habs
    (fun n => aux_standardBumpFinite_succ_abs_le_majorant n x)
end Auto
