-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.randomLevelLeftInverseClockAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:16:27.137115+00:00
-- url     : https://prove2.me/submissions/be7af720-0487-44f8-b7b1-7ef753305137

import Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The left inverse evaluated at a random local-time label is also almost
surely measurable. Dense labels suffice because the strict inverse is monotone
in its label on every path. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (L : NNReal → Omega → NNReal) (s : Omega → NNReal)
    (hL : ∀ t, Measurable (L t)) (hs : AEMeasurable s P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    AEMeasurable (fun w => excursionInverseClockLeftV2 L (s w) w) P := by
  classical
  let q := TopologicalSpace.denseSeq NNReal
  let D := range q
  have hD : Dense D := TopologicalSpace.denseRange_denseSeq NNReal
  letI : Countable D := (Set.countable_range q).to_subtype
  let S := hs.mk s
  have hS : Measurable S := hs.measurable_mk
  let R (u : D) (w : Omega) := excursionInverseClockV2 L u.val w
  have hR (u : D) : AEMeasurable (R u) P :=
    Bridges.randomLevelInverseClockAEMeasurableV2 P L
      (fun _ => u.val) hL aemeasurable_const hm
  have hU (u : D) : AEMeasurable
      (fun w => if u.val < s w then R u w else 0) P := by
    have h : Measurable (fun w =>
        if u.val < S w then (hR u).mk (R u) w else 0) :=
      Measurable.ite (measurableSet_lt measurable_const hS)
        (hR u).measurable_mk measurable_const
    apply h.aemeasurable.congr
    filter_upwards [hs.ae_eq_mk, (hR u).ae_eq_mk] with w hsw hrw
    change s w = S w at hsw
    rw [← hsw, ← hrw]
  have hM : AEMeasurable (fun w =>
      ⨆ u : D, if u.val < s w then R u w else 0) P := AEMeasurable.iSup hU
  apply hM.congr
  filter_upwards [] with w
  have hmono : Monotone (fun u => excursionInverseClockV2 L u w) := by
    intro a b hab
    unfold excursionInverseClockV2
    apply sInf_le_sInf
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hab.trans_lt hv, rfl⟩
  unfold excursionInverseClockLeftV2
  split
  next h =>
    simp [h]
  next h =>
    apply le_antisymm
    · apply iSup_le
      intro u
      split
      · rename_i hu
        exact le_sSup ⟨u.val, hu, rfl⟩
      · exact zero_le
    · apply sSup_le
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, huD, hvu, hus⟩ := hD.exists_between hv
      have hh := le_iSup
        (fun a : D => if a.val < s w then R a w else 0) ⟨u, huD⟩
      simp only [hus, if_true, R] at hh
      exact (hmono hvu.le).trans hh
