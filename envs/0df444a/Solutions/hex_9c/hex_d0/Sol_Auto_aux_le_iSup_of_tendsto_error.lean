-- Prove2me | solution 1 for Auto.aux_le_iSup_of_tendsto_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:54:55.728066+00:00
-- url     : https://prove2.me/submissions/b40ffb48-2678-4742-9641-db7fca6436ef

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
theorem _root_.solution {a S : ℝ≥0∞} {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (nhds 0)) (h : ∀ N, a ≤ S + e N) : a ≤ S := by
  have hright : Tendsto (fun N : ℕ => S + e N) atTop (nhds (S + 0)) :=
    tendsto_const_nhds.add he
  have hright' : Tendsto (fun N : ℕ => S + e N) atTop (nhds S) := by
    simpa using hright
  exact ge_of_tendsto' hright' h
end Auto
