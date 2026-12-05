-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.lower_passage_contact_eq_scaled_dual_creeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:27:57.985635+00:00
-- url     : https://prove2.me/submissions/7f8d27a7-537e-413b-8405-850572752d87

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (hx : x < 0) :
    (P {ω | postPassageValue X (tauMinus X x ω) ω = some x}).toReal =
      creepingProbability P (fun t ω => -(X t ω / (-x)))
        (fun _ => (⊤ : WithTop ℝ≥0)) 1 := by
  have hpos : 0 < -x := neg_pos.mpr hx
  have hcut (y : ℝ) : (1 : ℝ) < -(y / (-x)) ↔ y < x := by
    rw [← neg_div, lt_div_iff₀ hpos, one_mul, neg_lt_neg_iff]
  have hvalue (y : ℝ) : -(y / (-x)) - 1 = 0 ↔ y = x := by
    rw [sub_eq_zero, ← neg_div, div_eq_iff (ne_of_gt hpos), one_mul, neg_inj]
  have htime (ω : Ω) : Kyprianou.Ch05.strictUpcrossing
      (fun t w => -(X t w / (-x))) (fun _ => (⊤ : WithTop ℝ≥0)) 1 ω =
        tauMinus X x ω := by
    unfold Kyprianou.Ch05.strictUpcrossing tauMinus
    apply congrArg sInf
    ext T
    simp only [mem_image, mem_ofPred_eq, WithTop.coe_lt_top, true_and, hcut]
    exact ⟨fun ⟨t, ⟨ht, hv⟩, he⟩ => ⟨t, ht, he, hv⟩,
      fun ⟨t, ht, he, hv⟩ => ⟨t, ⟨ht, hv⟩, he⟩⟩
  unfold creepingProbability
  apply congrArg (fun S : Set Ω => (P S).toReal)
  ext ω
  simp only [mem_ofPred_eq, PassageFinite, Kyprianou.Ch05.passageOvershoot,
    passageFiniteTime, htime]
  cases he : tauMinus X x ω using WithTop.recTopCoe with
  | top => simp [postPassageValue]
  | coe t =>
      simp [postPassageValue, hvalue]
      change X t ω = x ↔ ((t : WithTop ℝ≥0) ≠ ⊤ ∧ X t ω = x)
      exact ⟨fun h => ⟨WithTop.coe_ne_top, h⟩, And.right⟩
