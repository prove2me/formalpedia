-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reverse_lifetime_agrees_with_total_progeny
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:49:56.691863+00:00
-- url     : https://prove2.me/submissions/036e3415-3ade-43ed-9ba0-f1348a7fa573

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch10_Bridges_occupation_inverse_below_total_progeny

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {ΩY ΩX : Type} [MeasurableSpace ΩY]
    (Y : CSBPRaw ΩY) (X : Time → ΩX → ℝ) (ωY : ΩY) (ωX : ΩX)
    (life : ΩX → Mass)
    (hm : Measurable (fun s : ℝ => Y.process s.toNNReal ωY))
    (hfinite : ∀ u : Time, (u : Mass) < Progeny.total Y.process ωY →
      Y.process (Clock.inverse (Clock.occupation Y.process ωY) (u : Mass)).toNNReal ωY ≠ ⊤)
    (hmatch : ∀ u : Time, Killing.atLifetime X life u ωX = lampertiReverse Y ωY u) :
    life ωX = Progeny.total Y.process ωY := by
  have H (u : Time) : (u : Mass) < life ωX ↔ (u : Mass) < Progeny.total Y.process ωY := by
    let φ := Clock.inverse (Clock.occupation Y.process ωY) (u : Mass)
    have hφ := Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny Y.process ωY hm (u : Mass)
    have he := hmatch u
    change (if (u : Mass) < life ωX then some (X u ωX) else none) =
      (if φ = ⊤ then none else
        (if Y.process φ.toNNReal ωY = ⊤ then none else some (Y.process φ.toNNReal ωY).toReal)) at he
    constructor
    · intro hu
      apply hφ.mp
      by_contra! hn
      change ⊤ ≤ φ at hn
      have hTop : φ = ⊤ := top_unique hn
      simp [hu,hTop] at he
    · intro hu
      by_contra! hn
      have hnot : ¬ (u : Mass) < life ωX := not_lt.mpr hn
      have hneq : φ ≠ ⊤ := (hφ.mpr hu).ne
      have hmass : Y.process φ.toNNReal ωY ≠ ⊤ := hfinite u hu
      simp [hnot,hneq,hmass] at he
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha,hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    exact ha.not_ge (H a |>.mp hb).le
  · by_contra! h
    obtain ⟨a,ha,hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    exact ha.not_ge (H a |>.mpr hb).le
