-- Prove2me | solution 1 for Auto.aux_measurePreserving_diagonalShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:10:55.398443+00:00
-- url     : https://prove2.me/submissions/4f5343b6-dbe2-460b-80be-06be8f3cb2cb

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution :
    MeasurePreserving (aux_diagonalShear : RealPlane → RealPlane) volume volume := by
  change MeasurePreserving (fun v : ℝ × ℝ => (v.1 + v.2, v.2))
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  exact measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)
end Auto
