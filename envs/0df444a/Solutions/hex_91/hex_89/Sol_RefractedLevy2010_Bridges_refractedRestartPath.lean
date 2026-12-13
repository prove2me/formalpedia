-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedRestartPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:00:01.40563+00:00
-- url     : https://prove2.me/submissions/09734ef7-332f-476b-82ab-21a95c50c04a

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0,
      U (s+t) ω = U s ω + (X.X (s+t) ω-X.X s ω) -
        δ * (∫ r in (0 : ℝ)..(t : ℝ),
          if b < U (s+r.toNNReal) ω then (1 : ℝ) else 0) := by
  filter_upwards [hU.2.2] with ω hEq
  intro s t
  let f (r : ℝ) : ℝ := if b < U r.toNNReal ω then 1 else 0
  have hFm : Measurable f := measurable_const.ite
    (measurableSet_lt measurable_const (hU.2.1.1.comp (measurable_real_toNNReal.prodMk measurable_const)))
    measurable_const
  have hfI (a z : ℝ) : IntervalIntegrable f volume a z :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hFm.aestronglyMeasurable
      (Eventually.of_forall fun r => by dsimp [f]; split_ifs <;> norm_num)
  have hshift : (∫ r in (0 : ℝ)..(t : ℝ), if b < U (s+r.toNNReal) ω then (1 : ℝ) else 0) =
      ∫ r in (s : ℝ)..((s+t : ℝ≥0) : ℝ), f r := by
    have he : (∫ r in (0 : ℝ)..(t : ℝ), if b < U (s+r.toNNReal) ω then (1 : ℝ) else 0) =
        ∫ r in (0 : ℝ)..(t : ℝ), f (r+(s : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr0 : 0 ≤ r := by rw [uIcc_of_le t.coe_nonneg] at hr; exact hr.1
      have hrs : (r+(s : ℝ)).toNNReal = s+r.toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_add,Real.coe_toNNReal _ (add_nonneg hr0 s.coe_nonneg),
          Real.coe_toNNReal _ hr0,add_comm]
      change (if b < U (s+r.toNNReal) ω then (1 : ℝ) else 0) = f (r+(s : ℝ))
      simp only [f,hrs]
    rw [he,intervalIntegral.integral_comp_add_right]
    simp [add_comm]
  rw [hshift,hEq (s+t),hEq s]
  simp only [← show ∀ r, (if b < U r.toNNReal ω then (1 : ℝ) else 0) = f r from fun _ => rfl]
  have hSplit := intervalIntegral.integral_interval_sub_left
    (hfI 0 ((s+t : ℝ≥0) : ℝ)) (hfI 0 (s : ℝ))
  rw [← hSplit]
  ring
