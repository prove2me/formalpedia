-- Prove2me | solution 1 for Kyprianou.Ch06.markedCountCutVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:45:11.676585+00:00
-- url     : https://prove2.me/submissions/e15a6c03-0b86-4f1e-be3a-5010d18be5c8

import Theorems.hex_a7.hex_c8.Thm_Kyprianou_Ch06_WorkerC_markedClockSampleCountThreshold
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Countable.Defs
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Recover an adapted contact-count process from its adapted marked clock. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (C : Omega → Set NNReal) (M : Nat → Omega → NNReal)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hGood : ∀ᵐ w ∂P, (∀ i, 0 < M i w) ∧
      ∀ t, (C w ∩ Ioc 0 t).Finite ∧
        L t w = ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w) :
    ∀ (T : NNReal) (k : Nat), ∃ E : Set Omega, @MeasurableSet Omega (F T) E ∧
      {w | k ≤ (C w ∩ Ioc 0 T).ncard} =ᵐ[P] E := by
  classical
  intro T k
  obtain ⟨r,hr⟩ := exists_surjective_nat ℚ≥0
  let q : Nat → NNReal := fun j => match j with
    | 0 => T
    | n+1 => min T (r n : NNReal)
  have hq (j : Nat) : q j ≤ T := by
    cases j with
    | zero => exact le_rfl
    | succ n => exact min_le_left _ _
  have hq0 : q 0 = T := rfl
  have hden (a b : NNReal) (hab : a < b) (hb : b ≤ T) :
      ∃ j : Nat, a < q j ∧ q j < b := by
    obtain ⟨d,had,hdb,_⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun _ : NNReal => (1 : Real)) a b hab zero_lt_one continuousWithinAt_const
    obtain ⟨j,hj⟩ := hr d
    refine ⟨j+1,?_⟩
    change a < min T (r j : NNReal) ∧ min T (r j : NNReal) < b
    rw [hj,min_eq_right (hdb.le.trans hb)]
    exact ⟨had,hdb⟩
  let N : Omega → Nat := fun w => (C w ∩ Ioc 0 T).ncard
  let E : Set Omega := {w | ∃ z : Fin (k+1) → Nat,
    Injective (fun i => L (q (z i)) w)}
  have hE : @MeasurableSet Omega (F T) E := by
    have he : E = ⋃ z : Fin (k+1) → Nat, ⋂ i : Fin (k+1), ⋂ j : Fin (k+1),
        {w | L (q (z i)) w = L (q (z j)) w → i = j} := by
      ext w
      simp [E,Function.Injective]
    rw [he]
    apply MeasurableSet.iUnion
    intro z
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i = j
    · simp [hij]
    · have h1 := (hL (q (z i))).mono (hF.1 (hq (z i))) le_rfl
      have h2 := (hL (q (z j))).mono (hF.1 (hq (z j))) le_rfl
      simpa only [hij,imp_false,Set.compl_setOf] using (measurableSet_eq_fun h1 h2).compl
  have he : {w | k ≤ N w} =ᵐ[P] E := by
    filter_upwards [hGood] with w hw
    apply propext
    change k ≤ (C w ∩ Ioc 0 T).ncard ↔
      ∃ z : Fin (k+1) → Nat, Injective (fun i => L (q (z i)) w)
    have hLw (t : NNReal) := (hw.2 t).2
    simp only [hLw]
    exact Kyprianou.Ch06.WorkerC.markedClockSampleCountThreshold
      (C w) (fun t => (hw.2 t).1) (fun i => M i w) hw.1 T q hq hq0 hden k
  exact ⟨E,hE,he⟩
