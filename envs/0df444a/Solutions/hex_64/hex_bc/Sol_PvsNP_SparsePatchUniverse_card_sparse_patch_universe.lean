-- Prove2me | solution 1 for PvsNP.SparsePatchUniverse.card_sparse_patch_universe
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T16:51:12.22943+00:00
-- url     : https://prove2.me/submissions/dc381ca8-7c8a-415b-9ed4-4672c67f4bb8

import Mathlib

set_option autoImplicit false

namespace SparsePatchUniverseProof

variable {Index Symbol : Type} [DecidableEq Index]

private def patches (base : Index → Symbol) : List (Option (Index × Symbol)) → Index → Symbol
  | [], atIndex => base atIndex
  | none :: rest, atIndex => patches base rest atIndex
  | some (key, replacement) :: rest, atIndex =>
    if atIndex = key then replacement else patches base rest atIndex

private theorem patches_padding (base : Index → Symbol) (n : ℕ) (i : Index) :
    patches base (List.replicate n none) i = base i := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, patches] using ih

private theorem patch_on_list (base edited : Index → Symbol) (indices : List Index)
    (padding : ℕ) (i : Index) :
    patches base (indices.map (fun j => some (j, edited j)) ++
      List.replicate padding none) i = if i ∈ indices then edited i else base i := by
  induction indices with
  | nil => simpa only [List.map_nil, List.nil_append, List.not_mem_nil,
      if_false] using patches_padding base padding i
  | cons head tail ih =>
    simp only [List.map_cons, List.cons_append, patches, List.mem_cons]
    by_cases here : i = head
    · subst head
      simp
    · simpa only [here, if_false, false_or] using ih

private theorem enumerates_by_fin {A : Type} (xs : List A) {n : ℕ} (length : xs.length = n) :
    ∃ f : Fin n → A, List.ofFn f = xs := by
  refine ⟨fun i => xs.get (Fin.cast length.symm i), ?_⟩
  apply List.ext_getElem
  · simp [length]
  · intro i hi hj
    simp

/-- Radius-m changes to one table can be specified by m slots, each either
empty or carrying one index and replacement symbol. This applies at the
granularity of individual bits or complete fixed-size raw blocks. -/
theorem card_sparse_patch_universe [Fintype Index] [Fintype Symbol] [DecidableEq Symbol]
    (base : Index → Symbol) (m : ℕ) :
    Nat.card {table : Index → Symbol //
      (Finset.univ.filter (fun i => table i ≠ base i)).card ≤ m} ≤
      (Fintype.card Index * Fintype.card Symbol + 1)^m := by
  classical
  let Table := {table : Index → Symbol //
    (Finset.univ.filter (fun i => table i ≠ base i)).card ≤ m}
  let Code := Fin m → Option (Index × Symbol)
  let decode (code : Code) := patches base (List.ofFn code)
  have find (t : Table) : ∃ code : Code, decode code = t.val := by
    let different := Finset.univ.filter (fun i => t.val i ≠ base i)
    let indices := different.toList
    have room : indices.length ≤ m := by simpa only [indices,Finset.length_toList] using t.prop
    let padded := indices.map (fun j => some (j,t.val j)) ++ List.replicate (m-indices.length) none
    have size : padded.length = m := by
      simp [padded, Nat.add_sub_of_le room]
    obtain ⟨code, listed⟩ := enumerates_by_fin padded size
    refine ⟨code,?_⟩
    funext i
    change patches base (List.ofFn code) i = t.val i
    rw [listed]
    change patches base (indices.map (fun j => some (j,t.val j)) ++
      List.replicate (m-indices.length) none) i = t.val i
    rw [patch_on_list]
    have here : i ∈ indices ↔ t.val i ≠ base i := by
      simp [indices,different]
    by_cases neq : t.val i ≠ base i
    · simp only [if_pos (here.mpr neq)]
    · have eq := not_ne_iff.mp neq
      rw [if_neg (fun member => neq (here.mp member)),eq]
  let encode (t : Table) : Code := (find t).choose
  have injective : Function.Injective encode := by
    intro t u equal
    apply Subtype.ext
    exact ((find t).choose_spec.symm.trans (congrArg decode equal)).trans (find u).choose_spec
  calc
    _ ≤ Nat.card Code := Nat.card_le_card_of_injective encode injective
    _ = _ := by simp [Code,Nat.card_eq_fintype_card,Fintype.card_prod]

end SparsePatchUniverseProof


theorem solution {Index Symbol : Type} [DecidableEq Index] [Fintype Index] [Fintype Symbol]
    [DecidableEq Symbol] (base : Index → Symbol) (m : ℕ) :
    Nat.card {table : Index → Symbol //
      (Finset.univ.filter (fun i => table i ≠ base i)).card ≤ m} ≤
      (Fintype.card Index * Fintype.card Symbol + 1)^m :=
  SparsePatchUniverseProof.card_sparse_patch_universe base m
