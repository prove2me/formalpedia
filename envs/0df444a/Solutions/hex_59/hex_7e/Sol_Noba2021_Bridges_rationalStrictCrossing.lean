-- Prove2me | solution 1 for Noba2021.Bridges.rationalStrictCrossing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:00:50.376782+00:00
-- url     : https://prove2.me/submissions/fc174eee-4faa-427a-8d12-f5be1ccea18f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (a : ℝ) (r : WithTop ℝ≥0)
    (hR : ∀ t, ContinuousWithinAt Y (Ici t) t) :
    firstAbove (fun t (_ : Unit) => Y t) a () < r ↔
      ∃ q : ℚ, 0 < Real.toNNReal q ∧ (Real.toNNReal q : WithTop ℝ≥0) < r ∧
        a < Y (Real.toNNReal q) := by
  let T (ω : Unit) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : 0 < t ∧ a < Y t), (t : ℝ≥0∞)
  have he : (firstAbove (fun t (_ : Unit) => Y t) a () : ℝ≥0∞) = T () := by
    unfold firstAbove
    apply le_antisymm
    · refine le_iInf (fun t => le_iInf (fun h => ?_))
      exact sInf_le (show (t : WithTop ℝ≥0) ∈ _ from ⟨t,h.1,h.2,rfl⟩)
    · apply le_sInf
      rintro s ⟨t,ht,hu,rfl⟩
      exact (iInf_le _ t).trans (iInf_le _ ⟨ht,hu⟩)
  rw [he]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := iInf_lt_iff.mp h
    obtain ⟨htn,hte⟩ := iInf_lt_iff.mp ht
    have ha : ∀ᶠ s in 𝓝[Ici t] t, a < Y s :=
      (hR t).eventually (Ioi_mem_nhds htn.2)
    have hb : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ≥0∞) < r :=
      ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds hte)
    have hev : ∀ᶠ s in 𝓝 t, s ∈ Ici t → (s : ℝ≥0∞) < r ∧ a < Y s := by
      filter_upwards [eventually_nhdsWithin_iff.1 ha,hb] with s h₁ h₂ hs
      exact ⟨h₂,h₁ hs⟩
    obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q,hqt,hqε⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
    have hq0 : 0 ≤ (q : ℝ) := t.coe_nonneg.trans hqt.le
    have hqco : ((Real.toNNReal q : ℝ≥0) : ℝ) = (q : ℝ) :=
      Real.coe_toNNReal _ hq0
    have hdist : dist (Real.toNNReal q) t < ε := by
      rw [NNReal.dist_eq,hqco,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
      linarith
    have hqt' : Real.toNNReal q ∈ Ici t := by
      change (t : ℝ) ≤ ((Real.toNNReal q : ℝ≥0) : ℝ)
      simpa [hqco] using hqt.le
    exact ⟨q,htn.1.trans_le hqt',hδ hdist hqt'⟩
  · rintro ⟨q,hqp,hqe,hqu⟩
    exact ((iInf_le _ (Real.toNNReal q)).trans (iInf_le _ ⟨hqp,hqu⟩)).trans_lt hqe
