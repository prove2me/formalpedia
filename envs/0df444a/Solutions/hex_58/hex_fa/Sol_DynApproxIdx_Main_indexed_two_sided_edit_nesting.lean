-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_two_sided_edit_nesting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:20:12.880315+00:00
-- url     : https://prove2.me/submissions/63f6b772-0461-4b7d-acfc-031f76e421bb

import Definitions.hex_78.hex_1f.Def_DynApproxIdx_Main_NestingEditRectangles
import Theorems.hex_16.hex_1a.Thm_DynApproxIdx_Main_indexed_errata_terminal_coordinates
import Theorems.hex_44.hex_fa.Thm_DynApproxIdx_Main_two_sided_terminal_reduction
open DynApproxIdx.Main DynApproxIdx.Main.NestingEdits DynApproxIdx.Main.IndexedErrata
open DynApproxIdx.Main.TerminalPairs DynApproxIdx.Main.ErrataDivergence PMEdits.Main
open scoped BigOperators

private theorem hasCost (p s : Word) : ∃ v : ℕ, ∃ t  ≤  s.length, ed p (s.take t) = v :=
  ⟨_,0,Nat.zero_le _,rfl⟩
private noncomputable def best (p s : Word) : ℕ := by
  classical
  exact Nat.find (hasCost p s)
private theorem best_spec (p s : Word) (k : ℕ) :
    best p s  ≤  k ↔ ∃ t  ≤  s.length, ed p (s.take t)  ≤  k := by
  classical
  constructor
  · intro l
    obtain ⟨t,ht,eq⟩ := Nat.find_spec (hasCost p s)
    exact ⟨t,ht,eq ▸ l⟩
  · rintro ⟨t,ht,l⟩
    exact (Nat.find_min' (hasCost p s) ⟨t,ht,rfl⟩).trans l

private theorem axis (ids : List ℕ) (key : ℕ → Word) (m k : ℕ) (p : Word) (hp : p.length ≤ m) (id : ℕ) (hi : id∈ids) :
    (axisHits (coords k m (dictionary ids key) id) (windows k m (dictionary ids key) p)).Nonempty ↔
      affordable (some (best p (key id))) k := by
  have E := (indexed_errata_terminal_coordinates k m (dictionary ids key) p hp id).1
  rw [E]
  have A : affordable (some (best p (key id))) k ↔ best p (key id)  ≤  k := by simp [affordable]
  rw [A,best_spec]
  constructor
  · rintro ⟨s,h,rest⟩
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    cases e
    exact rest
  · exact fun rest => ⟨key id,List.mem_map.mpr ⟨id,hi,rfl⟩,rest⟩

theorem solution (ids : List ℕ) (unique : ids.Nodup) (live : Set ℕ) (left right : ℕ → Word)
    (m k : ℕ) (p q : Word) (hp : p.length ≤ m) (hq : q.length ≤ m) :
    (∀ id, id ∈ query ids live left right m k p q ↔
      id∈ids ∧ id∈live ∧ ∃ x ≤ (left id).length, ∃ y ≤ (right id).length,
        ed p ((left id).take x) + ed q ((right id).take y)  ≤  k) ∧
    (∀ i id, id∈live →
      let pts := plane ids left right m k i
      RRValidFrom (active pts live) ((copyIndices pts id).map RROp.del) ∧
      ((copyIndices pts id).map RROp.del).foldl (fun (T : Set ℕ) op => op.apply T) (active pts live) =
        active pts (live \ {id})) ∧
    (∀ id, ∑ i ∈ Finset.range (k+1), (rowHits
      (coords i m (dictionary ids left) id) (coords (k-i) m (dictionary ids right) id)
      (windows i m (dictionary ids left) p) (windows (k-i) m (dictionary ids right) q)).card  ≤ 
        (k+1)*3^k) := by
  let L := dictionary ids left
  let R := dictionary ids right
  obtain ⟨exactSet,deletion,multiplicity,_⟩ := two_sided_terminal_reduction ids live k
    (fun i => coords i m L) (fun i => coords i m R) (fun i => windows i m L p) (fun i => windows i m R q)
    (fun id => some (best p (left id))) (fun id => some (best q (right id)))
    (fun _ _ id hi => axis _ _ _ _ _ hp id hi) (fun _ _ id hi => axis _ _ _ _ _ hq id hi)
  refine ⟨?_,fun i id h => deletion (plane ids left right m k i) id h,?_⟩
  · intro id
    change (∃ i ≤ k, id∈answers _ _ _ _) ↔ _
    refine (exactSet id).trans ?_
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    simp only [joint,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨_,_,rfl,rfl,l⟩
      obtain ⟨x,hx,cx⟩ := (best_spec p (left id) _).mp le_rfl
      obtain ⟨y,hy,cy⟩ := (best_spec q (right id) _).mp le_rfl
      exact ⟨x,hx,y,hy,(Nat.add_le_add cx cy).trans l⟩
    · rintro ⟨x,hx,y,hy,l⟩
      refine ⟨_,_,rfl,rfl,?_⟩
      exact (Nat.add_le_add ((best_spec _ _ _).mpr ⟨x,hx,le_rfl⟩)
        ((best_spec _ _ _).mpr ⟨y,hy,le_rfl⟩)).trans l
  · intro id
    apply multiplicity id 3
    all_goals
      intro i _
      have bound (z : Word) (key : ℕ → Word) (hz : z.length ≤ m) :
          (axisHits (coords i m (dictionary ids key) id) (windows i m (dictionary ids key) z)).card  ≤  3^i := by
        have h := (indexed_errata_terminal_coordinates i m (dictionary ids key) z hz id).2.2
        have identity : (dictionary ids key).map Prod.fst=ids := by simp [dictionary,List.map_map,Function.comp_def]
        rw [identity] at h
        have le : ids.count id  ≤  1 := List.nodup_iff_count_le_one.mp unique id
        exact h.trans (by simpa using Nat.mul_le_mul_right (3^i) le)
      first | exact bound p left hp | exact bound q right hq
