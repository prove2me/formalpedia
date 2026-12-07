-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.population_sup_exceeds_iff_strict_exit_before_extinction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:20:40.842391+00:00
-- url     : https://prove2.me/submissions/a3274d35-fdfb-4d01-bc77-9a42ac452af0

import Theorems.hex_68.hex_d9.Thm_Kyprianou_Ch10_SupremumRepair_later_rational_above
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup upcross extinction)

theorem solution 
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a : Time)
    (hR : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    (a : Mass) < populationSup Y w ↔ upcross Y a w < extinction Y w := by
  constructor
  · intro h
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := lt_sSup_iff.mp h
    obtain ⟨q,hq,hHigh⟩ := Kyprianou.Ch10.SupremumRepair.later_rational_above (hR t) ht
    let r := Real.toNNReal (q : ℝ)
    obtain ⟨p,hp,hPos⟩ := Kyprianou.Ch10.SupremumRepair.later_rational_above (hR r) (zero_le.trans_lt hHigh)
    let s := Real.toNNReal (p : ℝ)
    have hUp : upcross Y a w ≤ (r : Mass) := sInf_le
      ⟨ENNReal.coe_ne_top, ENNReal.coe_pos.mpr (zero_le.trans_lt hq), by simpa only [ENNReal.toNNReal_coe] using hHigh⟩
    have hDown : (s : Mass) ≤ extinction Y w := by
      apply le_sInf
      intro b hb
      rcases hb with ⟨hbTop,_,hbZero⟩
      by_contra! hs
      have hbs : b.toNNReal ≤ s := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hbTop]
        exact hs.le
      exact hPos.ne' (hAbs _ _ hbs hbZero)
    exact hUp.trans_lt (lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hp) hDown)
  · intro h
    obtain ⟨b,hb,_⟩ := sInf_lt_iff.mp h
    exact hb.2.2.trans_le (le_sSup (mem_range_self b.toNNReal))

