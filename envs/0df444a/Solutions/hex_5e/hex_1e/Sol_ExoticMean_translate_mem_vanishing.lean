-- Prove2me | solution 1 for ExoticMean.translate_mem_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:24.729052+00:00
-- url     : https://prove2.me/submissions/ce482118-38d7-4668-806b-4e3ac3191c1c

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
theorem _root_.solution (a : ℝ) (f : LinftyPer)
    (hf : f ∈ vanishingOnDenseOpen) : translate a f ∈ vanishingOnDenseOpen := by
  obtain ⟨O, hOo, hOd, hf⟩ := hf
  let P : Set ℝ := (fun r : ℝ => -a + r) ⁻¹' O
  have hPo : IsOpen P := hOo.preimage (continuous_const.add continuous_id)
  have hPd : Dense P := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have himage : IsOpen ((fun r : ℝ => -a + r) '' U) :=
      isOpenMap_add_left (-a) U hU
    obtain ⟨y, hy⟩ := hOd.inter_open_nonempty _ himage (hUne.image _)
    obtain ⟨r, hrU, rfl⟩ := hy.1
    exact ⟨r, hrU, hy.2⟩
  refine ⟨P, hPo, hPd, ?_⟩
  have hshift := (measurePreserving_add_left (volume : Measure ℝ) (-a)).quasiMeasurePreserving.ae hf
  filter_upwards [shift_ae a f.val, hshift] with r hr hfr
  intro hrP
  exact hr.trans (hfr hrP)
end ExoticMean
