-- Prove2me | solution 1 for Auto.aux_integrable_shear_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:28.900971+00:00
-- url     : https://prove2.me/submissions/ceb9387e-99de-41ce-9125-f92614e56a2d

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_3c.hex_09.Thm_Auto_aux_memW0_shear_difference
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {f : RealPlane → ℝ} (hf : MemW0 f) (t : ℝ) :
    Integrable (fun z : RealPlane × ℝ =>
      standardBump z.2 * (f (z.1 - z.2 • (t, t)) - f z.1)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Auto.aux_memW0_integrable_of_addHaar
    (aux_memW0_shear_difference hf t)
end Auto
