-- Prove2me | solution 1 for ExoticMean.norm_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:59.225918+00:00
-- url     : https://prove2.me/submissions/63fb33b3-0462-46bb-8e92-45b1f7b7707d

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
namespace ExoticMean
theorem _root_.solution (a : ℝ) (f : Ambient) : ‖shift a f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f
    (measurePreserving_add_left (volume : Measure ℝ) (-a))
end ExoticMean
