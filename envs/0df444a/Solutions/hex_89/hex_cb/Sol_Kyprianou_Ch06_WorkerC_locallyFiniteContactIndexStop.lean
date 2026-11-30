-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.locallyFiniteContactIndexStop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:17:37.191391+00:00
-- url     : https://prove2.me/submissions/817d627b-236b-4cb0-acd8-a567260056c1

import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The nth positive contact is a stopping time whenever the contact
count is adapted and the contacts are locally finite almost surely. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (C : Omega → Set NNReal)
    (hCount : ∀ t, @Measurable Omega Nat (F t) inferInstance (fun w => (C w ∩ Ioc 0 t).ncard))
    (hFin : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite)
    (n : Nat) (hn : 0 < n) :
    let T : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    IsStopTime F T ∧ (∀ᵐ w ∂P, T w ≠ ⊤ →
      0 < (T w).untopD 0 ∧ (T w).untopD 0 ∈ C w ∧
        (C w ∩ Ioc 0 ((T w).untopD 0)).ncard = n) := by
  classical
  dsimp only
  let T : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
    {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  have hcoe (z : WithTop NNReal) (hz : z ≠ ⊤) :
      ((z.untopD 0 : NNReal) : WithTop NNReal) = z := by
    cases z using WithTop.recTopCoe with
    | top => exact (hz rfl).elim
    | coe u => rfl
  have hAtt : ∀ᵐ w ∂P, T w ≠ ⊤ →
      0 < (T w).untopD 0 ∧ (T w).untopD 0 ∈ C w ∧
        (C w ∩ Ioc 0 ((T w).untopD 0)).ncard = n := by
    filter_upwards [hFin] with w hw
    intro hf
    obtain ⟨h1,h2,h3,_⟩ := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained
      (C w) hw n hn ((T w).untopD 0) (hcoe _ hf).symm
    exact ⟨h1,h2,h3⟩
  refine ⟨?_,hAtt⟩
  intro t
  let A := {w | T w ≤ (t : WithTop NNReal)}
  let B := {w | n ≤ (C w ∩ Ioc 0 t).ncard}
  have hB : @MeasurableSet Omega (F t) B :=
    measurableSet_le measurable_const (hCount t)
  have he : A =ᵐ[P] B := by
    filter_upwards [hFin,hAtt] with w hw ha
    apply propext
    change T w ≤ (t : WithTop NNReal) ↔ n ≤ (C w ∩ Ioc 0 t).ncard
    constructor
    · intro ht
      have hf := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) ht
      have hu : (T w).untopD 0 ≤ t := WithTop.coe_le_coe.mp ((hcoe _ hf).trans_le ht)
      have hm := (Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths (C w) hw (fun _ => 0)).1
      rw [← (ha hf).2.2]
      exact hm hu
    · intro ht
      exact sInf_le ⟨t,ht,rfl⟩
  have h1 : P (A \ B) = 0 := by
    apply measure_mono_null (t := {w | ¬ (w ∈ A ↔ w ∈ B)})
    · intro w hw h; exact hw.2 (h.mp hw.1)
    · rw [← ae_iff]
      filter_upwards [he] with w hw
      exact Iff.of_eq hw
  have h2 : P (B \ A) = 0 := by
    apply measure_mono_null (t := {w | ¬ (w ∈ A ↔ w ∈ B)})
    · intro w hw h; exact hw.2 (h.mpr hw.1)
    · rw [← ae_iff]
      filter_upwards [he] with w hw
      exact Iff.of_eq hw
  have hAB : A = (B \ (B \ A)) ∪ (A \ B) := by ext w; simp; tauto
  change @MeasurableSet Omega (F t) A
  rw [hAB]
  exact (hB.diff (hComplete t _ h2)).union (hComplete t _ h1)
