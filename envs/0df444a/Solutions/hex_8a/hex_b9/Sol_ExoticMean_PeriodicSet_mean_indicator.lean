-- Prove2me | solution 1 for ExoticMean.PeriodicSet.mean_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:44.295537+00:00
-- url     : https://prove2.me/submissions/4b8b0f90-45d7-4ba2-8cfa-9706fd30ffb1

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Theorems.hex_c4.hex_46.Thm_ExoticMean_one_ae
public import Theorems.hex_aa.hex_70.Thm_ExoticMean_PeriodicSet_indicator_ae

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
theorem _root_.solution (m : LinftyPer →L[ℝ] ℝ) (h1 : m one = 1)
    (hV : ∀ v ∈ vanishingOnDenseOpen, m v = 0)
    (O : PeriodicSet) (hOo : IsOpen O.carrier) (hOd : Dense O.carrier) :
    m O.indicator = 1 := by
  have hv : one - O.indicator ∈ vanishingOnDenseOpen := by
    refine ⟨O.carrier, hOo, hOd, ?_⟩
    filter_upwards [one_ae, O.indicator_ae,
      Lp.coeFn_sub one.val O.indicator.val] with r h1r hOr hsub
    intro hr
    change (one.val - O.indicator.val) r = 0
    simp only [Pi.sub_apply] at hsub
    rw [hsub, h1r, hOr]
    simp [hr]
  have h := hV (one - O.indicator) hv
  rw [map_sub, h1] at h
  linarith
end ExoticMean.PeriodicSet
