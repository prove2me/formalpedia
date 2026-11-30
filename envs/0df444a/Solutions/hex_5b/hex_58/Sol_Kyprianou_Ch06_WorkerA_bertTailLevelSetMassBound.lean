-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertTailLevelSetMassBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:32:55.49236+00:00
-- url     : https://prove2.me/submissions/e9785227-fcb3-410e-aed5-614a8c01d066

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- A bounded-below set with uniformly bounded closed tail masses has bounded mass. -/
theorem solution (mu : Measure Real) (s : Set Real) (C : ENNReal)
    (hb : BddBelow s) (h : ∀ x ∈ s, mu (Ici x) ≤ C) : mu s ≤ C := by
  by_cases hs : s.Nonempty
  · let a := sInf s
    have hsub : s ⊆ Ici a := fun x hx => csInf_le hb hx
    by_cases ha : a ∈ s
    · exact (measure_mono hsub).trans (h a ha)
    have hsub' : s ⊆ Ioi a := by
      intro x hx
      change a < x
      apply lt_of_le_of_ne (show a ≤ x from hsub hx)
      intro he
      apply ha
      rw [he]
      exact hx
    let T (n : Nat) := Ici (a + 1 / ((n : Real)+1))
    have hT (n : Nat) : mu (T n) ≤ C := by
      obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt hs
        (show sInf s < a + 1 / ((n : Real)+1) from lt_add_of_pos_right _ (by positivity))
      exact (measure_mono (Ici_subset_Ici.mpr hx'.le)).trans (h x hx)
    have hm : Monotone T := by
      intro n m hnm
      apply Ici_subset_Ici.mpr
      apply add_le_add_right
      apply one_div_le_one_div_of_le (by positivity)
      exact add_le_add_left (by exact_mod_cast hnm : (n : Real) ≤ m) 1
    have hu : (⋃ n, T n) = Ioi a := by
      ext x
      simp only [mem_iUnion,mem_Ioi,T,mem_Ici]
      constructor
      · rintro ⟨n,hn⟩
        exact (lt_add_of_pos_right a (by positivity : 0 < 1/((n : Real)+1))).trans_le hn
      · intro hx
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n,by linarith⟩
    calc
      mu s ≤ mu (Ioi a) := measure_mono hsub'
      _ = ⨆ n, mu (T n) := by rw [← hu,hm.measure_iUnion]
      _ ≤ C := iSup_le hT
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]
