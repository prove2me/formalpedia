-- Prove2me | solution 1 for Kyprianou.Ch06.monotoneCountArrivalAEMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:50:12.196915+00:00
-- url     : https://prove2.me/submissions/c3f238a7-e645-4ca2-9df2-a0099109374a

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Data.NNReal.Defs

open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A monotone count clock agrees almost surely with its rational-grid infimum. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (N : Omega → NNReal → Nat)
    (hm : ∀ t, Measurable (fun w => N w t))
    (hmono : ∀ᵐ w ∂P, Monotone (N w)) :
    AEMeasurable (fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ 0 < N w t})) P := by
  classical
  let g : Omega → WithTop NNReal := fun w =>
    ⨅ q : ℚ, if 0 < Real.toNNReal q ∧ 0 < N w (Real.toNNReal q)
      then (Real.toNNReal q : WithTop NNReal) else ⊤
  have hg : Measurable g := by
    apply Measurable.iInf
    intro q
    by_cases hq : 0 < Real.toNNReal q
    · simp only [hq, true_and]
      exact Measurable.ite (measurableSet_lt measurable_const (hm (Real.toNNReal q)))
        measurable_const measurable_const
    · simp [hq]
  apply hg.aemeasurable.congr
  filter_upwards [hmono] with w hw
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    change g w ≤ (t : WithTop NNReal)
    by_contra! h
    have hq : ∃ q : ℚ, t < Real.toNNReal q ∧
        (Real.toNNReal q : WithTop NNReal) < g w := by
      by_cases hz : g w = ⊤
      · obtain ⟨q, _, h1, _⟩ := (NNReal.lt_iff_exists_rat_btwn t (t+1)).mp
          (lt_add_of_pos_right t zero_lt_one)
        exact ⟨q, h1, by rw [hz]; exact WithTop.coe_lt_top _⟩
      · lift g w to NNReal using hz with z hz'
        obtain ⟨q, _, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn t z).mp (by exact_mod_cast h)
        exact ⟨q, h1, by exact_mod_cast h2⟩
    obtain ⟨q, h1, h2⟩ := hq
    have hpos : 0 < N w (Real.toNNReal q) := lt_of_lt_of_le ht.2 (hw h1.le)
    have hbound := iInf_le (fun q : ℚ =>
      if 0 < Real.toNNReal q ∧ 0 < N w (Real.toNNReal q)
      then (Real.toNNReal q : WithTop NNReal) else ⊤) q
    rw [if_pos ⟨ht.1.trans h1, hpos⟩] at hbound
    exact (not_lt_of_ge hbound) h2
  · apply le_iInf
    intro q
    split_ifs with hq
    · exact sInf_le ⟨Real.toNNReal q, hq, rfl⟩
    · exact le_top
