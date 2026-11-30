-- Prove2me | solution 1 for MarkovScattering.filters_of_orders
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:15:10.221651+00:00
-- url     : https://prove2.me/submissions/4d36bd74-7dbf-4ce7-843a-0a52a71fb36a

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings

open scoped BigOperators

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V]

private theorem filters_of_mem_shuffles (p : V → Bool) (u v : List V) {l : List V}
    (hu : ∀ x ∈ u, p x = true) (hv : ∀ x ∈ v, p x = false) (hl : l ∈ shuffles u v) :
    l.filter p = u ∧ l.filter (fun x => !(p x)) = v := by
  cases u with
  | nil =>
    have he : l = v := by simpa using hl
    subst l
    exact ⟨List.filter_eq_nil_iff.mpr (fun x hx => by simp [hv x hx]),
      List.filter_eq_self.mpr (fun x hx => by simp [hv x hx])⟩
  | cons a u =>
    cases v with
    | nil =>
      have he : l = a :: u := by simpa using hl
      subst l
      exact ⟨List.filter_eq_self.mpr hu,
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [hu x hx])⟩
    | cons b v =>
      have ha : p a = true := hu a (by simp)
      have hb : p b = false := hv b (by simp)
      rw [shuffles, Finset.mem_union] at hl
      rcases hl with hl | hl
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hl
        obtain ⟨hleft, hright⟩ :=
          filters_of_mem_shuffles p u (b :: v) (fun x hx => hu x (by simp [hx])) hv ht
        change List.filter p (a :: t) = a :: u ∧ List.filter (fun x => !p x) (a :: t) = b :: v
        simp [ha, hleft, hright]
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hl
        obtain ⟨hleft, hright⟩ :=
          filters_of_mem_shuffles p (a :: u) v hu (fun x hx => hv x (by simp [hx])) ht
        change List.filter p (b :: t) = a :: u ∧ List.filter (fun x => !p x) (b :: t) = b :: v
        simp [hb, hleft, hright]
termination_by u.length + v.length

end MarkovScattering

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering
variable {V K : Type*} [DecidableEq V]
theorem solution (A B : Finset V) (hAB : Disjoint A B)
    {u v l : List V} (hu : u ∈ orders A) (hv : v ∈ orders B) (hl : l ∈ shuffles u v) :
    l.filter (fun x => decide (x ∈ A)) = u ∧ l.filter (fun x => !decide (x ∈ A)) = v := by
  apply filters_of_mem_shuffles _ u v _ _ hl
  · intro x hx
    have hm := List.mem_toFinset.mpr hx
    rw [((mem_orders A u).mp hu).2] at hm
    simp [hm]
  · intro x hx
    have hm := List.mem_toFinset.mpr hx
    rw [((mem_orders B v).mp hv).2] at hm
    have hn : x ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hm
    simp [hn]
