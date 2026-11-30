-- Prove2me | solution 1 for FoundationsML.MultiClass.pi_measure_zero_of_related_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:43:20.102709+00:00
-- url     : https://prove2.me/submissions/385df555-fa08-41f0-84ef-b05009e52342

import Mathlib

open MeasureTheory

namespace K2

theorem main {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (Rel : X → X → Prop) (hsymm : ∀ x y, Rel x y → Rel y x)
    (hnull : ∀ y, D {x | Rel x y} = 0) (m : ℕ) : ∀ (B : Set (Fin m → X)), MeasurableSet B →
    (∀ S ∈ B, ∃ i j, i ≠ j ∧ Rel (S i) (S j)) →
    Measure.pi (fun _ : Fin m => D) B = 0 := by
  induction m with
  | zero =>
    intro B _ hBR
    have : B = ∅ := by
      ext S
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hS
      obtain ⟨i, _, _, _⟩ := hBR S hS
      exact i.elim0
    simp [this]
  | succ n ih =>
    intro B hB hBR
    set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0 with hE
    have hmp : MeasurePreserving E (Measure.pi (fun _ : Fin (n + 1) => D))
        (D.prod (Measure.pi fun _ : Fin n => D)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => D) 0
    set s : Set (X × (Fin n → X)) := E.symm ⁻¹' B with hs_def
    have hs : MeasurableSet s := E.symm.measurable hB
    have hBs : B = E ⁻¹' s := by
      simp [hs_def, Set.preimage_preimage]
    rw [hBs, hmp.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm hs]
    have hEsymm : ∀ x (T : Fin n → X), E.symm (x, T) = Fin.cons x T := by
      intro x T
      simp [hE, MeasurableEquiv.piFinSuccAbove]
      rfl
    set f : (Fin n → X) → ENNReal := fun T => D ((fun x => (x, T)) ⁻¹' s) with hf
    have hfm : Measurable f := measurable_measure_prodMk_right hs
    have hsub : {T | f T ≠ 0} ⊆ {T | ∃ i j, i ≠ j ∧ Rel (T i) (T j)} := by
      intro T hT
      by_contra hno
      simp only [Set.mem_ofPred_eq, not_exists, not_and] at hno
      apply hT
      apply measure_mono_null (t := ⋃ j : Fin n, {x | Rel x (T j)})
      · intro x hx
        have hx' : (Fin.cons x T : Fin (n + 1) → X) ∈ B := by
          have : E.symm (x, T) ∈ B := hx
          rwa [hEsymm] at this
        obtain ⟨i, j, hij, hr⟩ := hBR _ hx'
        refine Set.mem_iUnion.2 ?_
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' => exact ⟨j', by simpa using hr⟩
        | succ i' =>
          induction j using Fin.cases with
          | zero => exact ⟨i', hsymm _ _ (by simpa using hr)⟩
          | succ j' =>
            exact absurd (by simpa using hr) (hno i' j' (fun h => hij (by rw [h])))
      · exact measure_iUnion_null (fun j => hnull (T j))
    have hnullT : Measure.pi (fun _ : Fin n => D) {T | f T ≠ 0} = 0 :=
      ih _ (hfm (measurableSet_singleton 0).compl) hsub
    have hae : f =ᵐ[Measure.pi (fun _ : Fin n => D)] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simpa using hnullT
    rw [lintegral_congr_ae hae]
    simp

end K2

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (Rel : X → X → Prop) (hsymm : ∀ x y, Rel x y → Rel y x)
    (hnull : ∀ y, D {x | Rel x y} = 0) (m : ℕ) (B : Set (Fin m → X)) (hB : MeasurableSet B)
    (hBR : ∀ S ∈ B, ∃ i j, i ≠ j ∧ Rel (S i) (S j)) :
    Measure.pi (fun _ : Fin m => D) B = 0 :=
  K2.main D Rel hsymm hnull m B hB hBR
