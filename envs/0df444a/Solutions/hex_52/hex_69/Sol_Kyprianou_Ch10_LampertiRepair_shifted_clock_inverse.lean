-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.shifted_clock_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:16:13.702008+00:00
-- url     : https://prove2.me/submissions/55b93f45-7d17-4af8-8911-5da474e86c3b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (A B : Time → Mass) (a s t : Time)
    (hA : Monotone A) (ha : A a = s)
    (hAdd : ∀ r : Time, A (a+r) = (s : Mass) + B r) :
    Clock.inverse A (↑(s+t)) = (a : Mass) + Clock.inverse B (t : Mass) := by
  let S : Set Mass := {r | r ≠ ⊤ ∧ (s+t : Time) < A r.toNNReal}
  let U : Set Mass := {r | r ≠ ⊤ ∧ (t : Mass) < B r.toNNReal}
  have hEq : S = (fun r : Mass => (a : Mass)+r) '' U := by
    ext z
    constructor
    · intro hz
      have hza : a ≤ z.toNNReal := by
        by_contra! h
        have hle : A z.toNNReal ≤ (s+t : Time) := by
          calc
            _ ≤ A a := hA h.le
            _ = (s : Mass) := ha
            _ ≤ _ := ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le)
        exact hz.2.not_ge hle
      let r := z.toNNReal - a
      have hr : a+r = z.toNNReal := add_tsub_cancel_of_le hza
      refine ⟨(r : Mass),⟨ENNReal.coe_ne_top,?_⟩,?_⟩
      · change (t : Mass) < B r
        have H := hz.2
        rw [← hr,hAdd, ENNReal.coe_add] at H
        exact lt_of_not_ge (fun hn => H.not_ge (add_le_add_right hn _))
      · change (a : Mass)+(r : Mass) = z
        rw [← ENNReal.coe_add,hr,ENNReal.coe_toNNReal hz.1]
    · rintro ⟨r,hr,rfl⟩
      have hr' : r ≠ ⊤ := hr.1
      have he : (a : Mass)+r = ((a+r.toNNReal : Time) : Mass) := by
        rw [ENNReal.coe_add,ENNReal.coe_toNNReal hr']
      refine ⟨by change (a : Mass)+r ≠ ⊤; rw [he]; exact ENNReal.coe_ne_top, ?_⟩
      change ((s+t : Time) : Mass) < A ((a : Mass)+r).toNNReal
      rw [he,ENNReal.toNNReal_coe,hAdd, ENNReal.coe_add]
      exact ENNReal.add_lt_add_left ENNReal.coe_ne_top hr.2
  change sInf S = (a : Mass) + sInf U
  rw [hEq]
  rw [sInf_image, ENNReal.add_sInf]
