-- Prove2me | solution 1 for SublinearChoresMMS.Disposal.costShare_spec
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:57.501668+00:00
-- url     : https://prove2.me/submissions/88c8822a-dba5-4ac3-8b98-15906b0ce1fb

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

import Definitions.hex_91.hex_49.Def_SublinearChoresMMS_Disposal_Setting

set_option autoImplicit false
open scoped BigOperators
noncomputable section

private theorem neg_iSup_finite {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → ℝ) : -(⨆ i, f i) = ⨅ i, -f i := by
  apply le_antisymm
  · apply le_ciInf
    intro i
    exact neg_le_neg (le_ciSup (Set.finite_range f).bddAbove i)
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := f)
    rw [← hi]
    exact ciInf_le (Set.finite_range (fun i => -f i)).bddBelow i

private theorem neg_iInf_finite {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → ℝ) : -(⨅ i, f i) = ⨆ i, -f i := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := f)
    rw [← hi]
    exact le_ciSup (Set.finite_range (fun i => -f i)).bddAbove i
  · apply ciSup_le
    intro i
    exact neg_le_neg (ciInf_le (Set.finite_range f).bddBelow i)

theorem solution {m d : ℕ} (hd : 0 < d) (u : Fin m → ℝ) :
    SublinearChoresMMS.Disposal.costShare u d =
      ⨅ A : Fin m → Fin d, ⨆ j : Fin d,
        (∑ e ∈ Finset.univ.filter (fun e => A e = j), u e) ∧
    (∃ A : Fin m → Fin d, ∀ j,
      (∑ e ∈ Finset.univ.filter (fun e => A e = j), u e) ≤
        SublinearChoresMMS.Disposal.costShare u d) ∧
    ∀ A : Fin m → Fin d, ∃ j,
      SublinearChoresMMS.Disposal.costShare u d ≤
        ∑ e ∈ Finset.univ.filter (fun e => A e = j), u e := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let c : (Fin m → Fin d) → Fin d → ℝ :=
    fun A j => ∑ e ∈ Finset.univ.filter (fun e => A e = j), u e
  have hvalue : SublinearChoresMMS.Disposal.costShare u d =
      ⨅ A : Fin m → Fin d, ⨆ j : Fin d, c A j := by
    change -(⨆ A : Fin m → Fin d, ⨅ j : Fin d, -c A j) = _
    simp_rw [neg_iSup_finite, neg_iInf_finite, neg_neg]
  refine ⟨hvalue, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := exists_eq_ciInf_of_finite
      (f := fun A : Fin m → Fin d => ⨆ j : Fin d, c A j)
    refine ⟨A, fun j => ?_⟩
    change c A j ≤ _
    calc
      c A j ≤ ⨆ j : Fin d, c A j :=
        le_ciSup (Set.finite_range (c A)).bddAbove j
      _ = ⨅ A : Fin m → Fin d, ⨆ j : Fin d, c A j := hA
      _ = SublinearChoresMMS.Disposal.costShare u d := hvalue.symm
  · intro A
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := c A)
    refine ⟨j, ?_⟩
    change _ ≤ c A j
    calc
      SublinearChoresMMS.Disposal.costShare u d =
          ⨅ A : Fin m → Fin d, ⨆ j : Fin d, c A j := hvalue
      _ ≤ ⨆ j : Fin d, c A j :=
        ciInf_le (Set.finite_range
          (fun A : Fin m → Fin d => ⨆ j : Fin d, c A j)).bddBelow A
      _ = c A j := hj.symm
