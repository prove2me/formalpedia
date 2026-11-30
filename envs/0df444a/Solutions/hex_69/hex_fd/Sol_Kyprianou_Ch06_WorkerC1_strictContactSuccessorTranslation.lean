-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.strictContactSuccessorTranslation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:19:52.03613+00:00
-- url     : https://prove2.me/submissions/54aef1a4-22ca-4a8e-bb0b-5bccdb84ec09

import Mathlib
import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (C D : Set NNReal) (s d : NNReal)
    (hD : ∀ t : NNReal, t ∈ D ↔ s+t ∈ C)
    (a : WithTop NNReal) :
    (s : WithTop NNReal) +
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | a + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ D}) =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | ((s : WithTop NNReal) + a) + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C}) := by
  let A : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
    {r | a + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ D}
  let B : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
    {r | ((s : WithTop NNReal) + a) + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C}
  change (s : WithTop NNReal) + sInf A = sInf B
  have hAB (r : NNReal) (hr : (r : WithTop NNReal) ∈ A) :
      ((s+r : NNReal) : WithTop NNReal) ∈ B := by
    obtain ⟨u,hu,he⟩ := hr
    have h := WithTop.coe_injective he
    subst u
    refine ⟨s+r,⟨?_,(hD r).mp hu.2⟩,rfl⟩
    rw [WithTop.coe_add,add_assoc]
    exact (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).mpr hu.1
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    have hsr : s ≤ r := by
      have hs : (s : WithTop NNReal) ≤ ((s : WithTop NNReal) + a) + (d : WithTop NNReal) :=
        (le_add_of_nonneg_right (zero_le : 0 ≤ a)).trans (le_add_of_nonneg_right (zero_le : 0 ≤ (d : WithTop NNReal)))
      exact WithTop.coe_le_coe.mp (hs.trans hr.1.le)
    have hsum : s + (r-s) = r := add_tsub_cancel_of_le hsr
    have hmem : ((r-s : NNReal) : WithTop NNReal) ∈ A := by
      refine ⟨r-s,⟨?_,(hD (r-s)).mpr (by rw [hsum]; exact hr.2)⟩,rfl⟩
      have hh := hr.1
      rw [← hsum,WithTop.coe_add,add_assoc] at hh
      exact (WithTop.add_lt_add_iff_left WithTop.coe_ne_top).mp hh
    have hh := add_le_add_right (sInf_le hmem) (s : WithTop NNReal)
    rw [← WithTop.coe_add,hsum] at hh
    exact hh
  · cases hB : sInf B using WithTop.recTopCoe with
    | top =>
      have hempty : A = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨r,hr,rfl⟩
        have hh := sInf_le (hAB r ⟨r,hr,rfl⟩)
        rw [hB] at hh
        exact WithTop.not_top_le_coe _ hh
      rw [hempty,sInf_empty,WithTop.add_top]
    | coe b =>
      by_cases hbs : b ≤ s
      · exact (WithTop.coe_le_coe.mpr hbs).trans (le_add_of_nonneg_right (zero_le : 0 ≤ sInf A))
      · have hsb := le_of_not_ge hbs
        have hle : ((b-s : NNReal) : WithTop NNReal) ≤ sInf A := by
          apply le_sInf
          rintro _ ⟨r,hr,rfl⟩
          have hh := sInf_le (hAB r ⟨r,hr,rfl⟩)
          rw [hB] at hh
          exact WithTop.coe_le_coe.mpr (tsub_le_iff_right.mpr (by simpa [add_comm] using WithTop.coe_le_coe.mp hh))
        have hh := add_le_add_right hle (s : WithTop NNReal)
        rw [← WithTop.coe_add,add_tsub_cancel_of_le hsb] at hh
        exact hh
