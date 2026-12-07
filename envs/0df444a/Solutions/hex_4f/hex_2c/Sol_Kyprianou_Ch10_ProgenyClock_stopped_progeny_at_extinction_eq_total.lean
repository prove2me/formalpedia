-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.stopped_progeny_at_extinction_eq_total
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:44:54.173454+00:00
-- url     : https://prove2.me/submissions/36d749dc-7fca-4e08-864d-055f04affedf

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    stoppedProgenyV3 Y w (extinction Y w) = Progeny.total Y.process w := by
  let τ := extinction Y w
  by_cases hτ : τ = ⊤
  · exact if_pos hτ
  rw [stoppedProgenyV3,if_neg hτ,Progeny.total]
  let I := Ico (0 : ℝ) τ.toReal
  let f := fun z : ℝ => Y.process z.toNNReal w
  have hI : MeasurableSet I := measurableSet_Ico
  have hSub : I ∩ Ici (0 : ℝ) = I := inter_eq_left.mpr fun _ h => h.1
  change (∫⁻ z in I, f z) = ∫⁻ z in Ici (0 : ℝ), f z
  rw [← hSub, ← setLIntegral_indicator hI]
  apply lintegral_congr_ae
  have hNull : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ τ.toReal := by
    rw [ae_iff]
    have hS : {r : ℝ | ¬ r ≠ τ.toReal} = {τ.toReal} := by ext r; simp
    rw [hS,measure_singleton]
  filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))),
    ae_restrict_of_ae hNull] with z hz hne
  by_cases h : z ∈ I
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  symm
  have hzr : τ.toReal < z := by
    have hzle : τ.toReal ≤ z := le_of_not_gt fun hlt => h ⟨hz,hlt⟩
    exact lt_of_le_of_ne hzle hne.symm
  have hzτ : τ < (z.toNNReal : Mass) := by
    rw [← ENNReal.coe_toNNReal hτ, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ hz]
    exact hzr
  obtain ⟨u,hu,hu'⟩ := sInf_lt_iff.mp hzτ
  exact hAbs u.toNNReal z.toNNReal (ENNReal.toNNReal_mono ENNReal.coe_ne_top hu'.le) hu.2.2

