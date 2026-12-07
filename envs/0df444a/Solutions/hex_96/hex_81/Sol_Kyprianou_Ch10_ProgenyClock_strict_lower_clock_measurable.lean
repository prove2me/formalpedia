-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.strict_lower_clock_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:19:08.875672+00:00
-- url     : https://prove2.me/submissions/929a7dcd-5c33-479d-b52d-7331468412cf

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstBelow)

private theorem rat_strict_lower_before {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (w : Ω) (s : Time) (t : Mass) (a : ℝ) (hpos : 0 < s)
    (hs : X.path s w < a) (hst : (s : Mass) < t) :
    ∃ q : ℚ, 0 < Real.toNNReal (q : ℝ) ∧ (Real.toNNReal (q : ℝ) : Mass) < t ∧
      X.path (Real.toNNReal (q : ℝ)) w < a := by
  have hn := (hX.1 w s).eventually (gt_mem_nhds hs)
  have ht : ∀ᶠ r : Time in nhdsWithin s (Ici s), (r : Mass) < t :=
    nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hst))
  have hnht := hn.and ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnht
  let b := Real.toNNReal ((s : ℝ) + ε / 2)
  have hb : (b : ℝ) = (s : ℝ) + ε / 2 := Real.coe_toNNReal _ (by positivity)
  have hsb : s < b := by
    apply NNReal.coe_lt_coe.mp
    rw [hb]
    linarith
  obtain ⟨q, _, hq₁, hq₂⟩ :=
    ENNReal.lt_iff_exists_rat_btwn.mp (ENNReal.coe_lt_coe.mpr hsb)
  let r := Real.toNNReal (q : ℝ)
  have hr₁ : s < r := ENNReal.coe_lt_coe.mp hq₁
  have hr₂ : r < b := ENNReal.coe_lt_coe.mp hq₂
  have hdist : dist r s < ε := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr₁.le))]
    have hh := NNReal.coe_lt_coe.mpr hr₂
    rw [hb] at hh
    linarith
  obtain ⟨hneg, hcut⟩ := hball ⟨Metric.mem_ball.mpr hdist, hr₁.le⟩
  exact ⟨q,hpos.trans hr₁,hcut,hneg⟩

/-- The actual strict downward passage time is measurable by testing the
right-continuous path at countably many rational times. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (a : ℝ) :
    Measurable (firstBelow X a) := by
  classical
  apply measurable_of_Iio
  intro t
  let A := fun q : ℚ => if 0 < Real.toNNReal (q : ℝ) ∧ (Real.toNNReal (q : ℝ) : Mass) < t
    then (X.path (Real.toNNReal (q : ℝ))) ⁻¹' Iio a else ∅
  have hE : (firstBelow X a) ⁻¹' Iio t = ⋃ q : ℚ, A q := by
    ext w
    constructor
    · intro hw
      change sInf {s : Mass | s ≠ ⊤ ∧ 0 < s ∧ X.path s.toNNReal w < a} < t at hw
      obtain ⟨s, ⟨hfin, hpos, hneg⟩, hst⟩ := sInf_lt_iff.mp hw
      rw [← ENNReal.coe_toNNReal hfin] at hst
      have hPosN : 0 < s.toNNReal := by
        rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal hfin]
        exact hpos
      obtain ⟨q,hqpos,hqt,hqneg⟩ := rat_strict_lower_before X hX w s.toNNReal t a hPosN hneg hst
      have hq' : 0 < Real.toNNReal (q : ℝ) ∧ (Real.toNNReal (q : ℝ) : Mass) < t := ⟨hqpos,hqt⟩
      exact mem_iUnion.mpr ⟨q, by simpa only [A, if_pos hq', mem_preimage, mem_Iio] using hqneg⟩
    · intro hw
      obtain ⟨q,hq⟩ := mem_iUnion.mp hw
      by_cases hqt : 0 < Real.toNNReal (q : ℝ) ∧ (Real.toNNReal (q : ℝ) : Mass) < t
      · have hqneg : X.path (Real.toNNReal (q : ℝ)) w < a := by simpa only [A, if_pos hqt, mem_preimage, mem_Iio] using hq
        change sInf {s : Mass | s ≠ ⊤ ∧ 0 < s ∧ X.path s.toNNReal w < a} < t
        exact sInf_lt_iff.mpr ⟨(Real.toNNReal (q : ℝ) : Mass),
          ⟨ENNReal.coe_ne_top, ENNReal.coe_pos.mpr hqt.1, by simpa using hqneg⟩, hqt.2⟩
      · dsimp only [A] at hq
        rw [if_neg hqt] at hq
        exact hq.elim
  rw [hE]
  apply MeasurableSet.iUnion
  intro q
  unfold A
  split
  · exact X.coordinate_measurable _ measurableSet_Iio
  · exact MeasurableSet.empty

