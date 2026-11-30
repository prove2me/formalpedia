-- Prove2me | solution 1 for ExoticMean.PeriodicSet.indicator_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:03:51.430702+00:00
-- url     : https://prove2.me/submissions/b4372b8a-7b6f-4dfa-8820-059545d90ae7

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
open ExoticMean.PeriodicSet
namespace ExoticMean.PeriodicSet
theorem _root_.solution (O : PeriodicSet) :
    ⇑O.indicator.val =ᵐ[volume] O.carrier.indicator (fun _ => (1 : ℝ)) :=
  linftyIndicator_ae volume O.carrier O.measurable
end ExoticMean.PeriodicSet
