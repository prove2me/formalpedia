-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.reverse_high_observation_is_after_population_exit_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:23:26.679909+00:00
-- url     : https://prove2.me/submissions/a95da224-efd0-4b0c-8cf6-775ab586f5a1

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Theorems.hex_04.hex_09.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_value_le_level_at_finite_inverse
open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a u : Time) (v : ℝ)
    (h0 : Y.process 0 w ≤ (a : Mass))
    (hRev : lampertiReverse Y w u = some v) (hv : (a : ℝ) < v) :
    upcross Y a w < ⊤ ∧ stoppedProgenyV3 Y w (upcross Y a w) ≤ (u : Mass) := by
  let A := Clock.occupation Y.process w
  let φ := Clock.inverse A (u : Mass)
  have he : (if φ = ⊤ then none else
    if Y.process φ.toNNReal w = ⊤ then none else some (Y.process φ.toNNReal w).toReal) = some v := hRev
  have hf : φ ≠ ⊤ := by intro ht; simp [ht] at he
  have hmass : Y.process φ.toNNReal w ≠ ⊤ := by intro ht; simp [hf,ht] at he
  have hve : (Y.process φ.toNNReal w).toReal = v := by simpa [hf,hmass] using he
  have hHigh : (a : Mass) < Y.process φ.toNNReal w := by
    apply (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hmass).mp
    simpa [hve] using hv
  have hpos : 0 < φ := by
    by_contra! h
    have hz : φ = 0 := le_antisymm h bot_le
    exact hHigh.not_ge (by simpa [hz] using h0)
  have hτφ : upcross Y a w ≤ φ := sInf_le ⟨hf,hpos,hHigh⟩
  have ht : upcross Y a w < ⊤ := hτφ.trans_lt hf.lt_top
  refine ⟨ht,?_⟩
  have hI : Clock.inverse A (u : Mass) = (φ.toNNReal : Mass) := (ENNReal.coe_toNNReal hf).symm
  have hA := Kyprianou.Ch10.LampertiRepair.occupation_clock_value_le_level_at_finite_inverse (fun s : ℝ => Y.process s.toNNReal w)
    (u : Mass) φ.toNNReal hI
  refine (le_trans ?_ hA)
  rw [stoppedProgenyV3,if_neg ht.ne]
  apply lintegral_mono_set
  intro s hs
  have hle : (upcross Y a w).toReal ≤ φ.toReal := ENNReal.toReal_mono hf hτφ
  exact ⟨hs.1,hs.2.le.trans hle⟩

