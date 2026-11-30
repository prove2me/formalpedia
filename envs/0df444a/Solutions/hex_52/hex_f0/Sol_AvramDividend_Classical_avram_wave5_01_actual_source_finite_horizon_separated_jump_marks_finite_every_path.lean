-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave5_01_actual_source_finite_horizon_separated_jump_marks_finite_every_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-01T13:55:31.055191+00:00
-- url     : https://prove2.me/submissions/8e341b81-1bd2-4fe4-811b-898a0b91ba01

import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_7b.hex_21.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_jumpmark_vanish_from_left
import Theorems.hex_94.hex_77.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_jumpmark_vanish_from_right

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal

/-- Every genuine source path has only finitely many jumps bounded away
from zero on a compact nonnegative-time horizon, even in the UBV regime. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (ω : Ω) (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    {u : ℝ≥0 |
      0 < u ∧ u ≤ T ∧
      δ ≤ dist (X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u) 0}.Finite := by
  let mark : ℝ≥0 → ℝ := fun u =>
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u
  let S : Set ℝ≥0 := {u | 0 < u ∧ u ≤ T ∧ δ ≤ dist (mark u) 0}
  change S.Finite
  by_contra hfinite
  have hinf : S.Infinite := hfinite
  have hsubset : S ⊆ Set.Icc (0 : ℝ≥0) T := by
    intro u hu
    exact ⟨le_of_lt hu.1, hu.2.1⟩
  obtain ⟨a, haK, hacc⟩ :=
    hinf.exists_accPt_of_subset_isCompact isCompact_Icc hsubset
  have hR : {u : ℝ≥0 | dist (mark u) 0 < δ} ∈ (𝓝[>] a) :=
    (Metric.tendsto_nhds.mp
      (avram_wave5_01_actual_source_jumpmark_vanish_from_right X ω a)) δ hδ
  obtain ⟨UR, hUR, hURsub⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hR
  by_cases ha0 : a = 0
  · obtain ⟨y, hy, hneq⟩ :=
      (accPt_iff_nhds.mp hacc) UR hUR
    rcases hy with ⟨hyUR, hyS⟩
    have hypos : 0 < y := hyS.1
    have hsmall : dist (mark y) 0 < δ :=
      hURsub ⟨hyUR, by simpa [ha0] using hypos⟩
    exact (not_le_of_gt hsmall) hyS.2.2
  · have ha_pos : 0 < a := lt_of_le_of_ne
      (zero_le : (0 : ℝ≥0) ≤ a) (Ne.symm ha0)
    have hL : {u : ℝ≥0 | dist (mark u) 0 < δ} ∈ (𝓝[<] a) :=
      (Metric.tendsto_nhds.mp
        (avram_wave5_01_actual_source_jumpmark_vanish_from_left X ω a ha_pos))
          δ hδ
    obtain ⟨UL, hUL, hULsub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hL
    obtain ⟨y, hy, hneq⟩ :=
      (accPt_iff_nhds.mp hacc) (UR ∩ UL) (inter_mem hUR hUL)
    rcases hy with ⟨hyU, hyS⟩
    rcases lt_or_gt_of_ne hneq with hya | hay
    · have hsmall : dist (mark y) 0 < δ :=
        hULsub ⟨hyU.2, hya⟩
      exact (not_le_of_gt hsmall) hyS.2.2
    · have hsmall : dist (mark y) 0 < δ :=
        hURsub ⟨hyU.1, hay⟩
      exact (not_le_of_gt hsmall) hyS.2.2
