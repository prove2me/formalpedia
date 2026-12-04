-- Prove2me | solution 1 for finiteAtomicCountsAndHitsOnHalfOpenRectanglesV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:27:34.789285+00:00
-- url     : https://prove2.me/submissions/978121b1-70c1-4fd9-bd7a-8f13937aa565

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem atomicMeasureMeasurableCountEncardV10
    {E : Type} [MeasurableSpace E] (A S : Set E) (hS : MeasurableSet S)
    :
    (Measure.sum (fun a : A => Measure.dirac a.val)) S = ((A ∩ S).encard : ENNReal) := by
  classical
  rw [Measure.sum_apply _ hS]
  have hD (a : A) : Measure.dirac a.val S =
      {a : A | a.val ∈ S}.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hS]
    by_cases hk : a.val ∈ S <;> simp [hk]
  simp_rw [hD]
  rw [← tsum_subtype]
  let e : {a : A // a.val ∈ S} ≃ ↑(A ∩ S) := {
    toFun a := ⟨a.val.val,a.val.property,a.property⟩
    invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inv a := rfl
    right_inv a := rfl }
  calc
    (∑' (_ : {a : A // a.val ∈ S}), (1 : ENNReal)) =
        ∑' (_ : ↑(A ∩ S)), (1 : ENNReal) := e.tsum_eq (fun _ : ↑(A ∩ S) => (1 : ENNReal))
    _ = _ := ENNReal.tsum_set_one _

theorem solution
    {E : Type} [MeasurableSpace E] (S : Set (NNReal × E)) (M : Measure (NNReal × E))
    (hp : ∀ a ∈ S, 0 < a.1) (hf : ∀ t, {a ∈ S | a.1 ≤ t}.Finite)
    (hM : M = Measure.sum (fun a : S => Measure.dirac a.val)) :
    (∀ s t (B : Set E), MeasurableSet B →
      M (Ioc s t ×ˢ B) = ((S ∩ (Ioc s t ×ˢ B)).ncard : ENNReal)) ∧
    (∀ t (B : Set E), MeasurableSet B →
      (M (Ioc 0 t ×ˢ B) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B)) := by
  classical
  have ff (s t) (B : Set E) : (S ∩ (Ioc s t ×ˢ B)).Finite :=
    (hf t).subset (fun a ha => ⟨ha.1,ha.2.1.2⟩)
  have h (s t) (B : Set E) (hB : MeasurableSet B) :
      M (Ioc s t ×ˢ B) = ((S ∩ (Ioc s t ×ˢ B)).ncard : ENNReal) := by
    rw [hM,atomicMeasureMeasurableCountEncardV10 S _ (measurableSet_Ioc.prod hB),← (ff s t B).cast_ncard_eq]
    rfl
  refine ⟨h,?_⟩
  intro t B hB
  rw [h _ _ _ hB,Nat.cast_ne_zero,Nat.pos_iff_ne_zero.symm,Set.ncard_pos (ff _ _ _)]
  exact ⟨fun ⟨a,ha,⟨_,ht⟩,hb⟩ => ⟨a,ha,ht,hb⟩,fun ⟨a,ha,ht,hb⟩ => ⟨a,ha,⟨hp a ha,ht⟩,hb⟩⟩
