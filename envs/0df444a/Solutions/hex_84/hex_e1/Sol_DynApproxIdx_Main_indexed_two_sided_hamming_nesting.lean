-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_two_sided_hamming_nesting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:29:29.031712+00:00
-- url     : https://prove2.me/submissions/9db705d1-18e4-4495-b2d9-fded07d3204c

import Definitions.hex_57.hex_35.Def_DynApproxIdx_Main_NestingSubstitutionRectangles
import Theorems.hex_fc.hex_a8.Thm_DynApproxIdx_Main_indexed_substitution_terminal_coordinates
import Theorems.hex_44.hex_fa.Thm_DynApproxIdx_Main_two_sided_terminal_reduction
open DynApproxIdx.Main DynApproxIdx.Main.NestingEdits DynApproxIdx.Main.NestingSubstitutions
open DynApproxIdx.Main.SubstitutionCoordinates DynApproxIdx.Main.TerminalPairs DynApproxIdx.Main.ErrataDivergence
open HammingSumset729.Approximation
open scoped BigOperators

private def cost (p s : Word) : Option ℕ :=
  if p.length ≤ s.length then some (distance p (s.take p.length)) else none

private theorem axis (ids : List ℕ) (key : ℕ → Word) (m k : ℕ) (p : Word) (hp : p.length ≤ m) (id : ℕ) (hi : id∈ids) :
    (axisHits (coordsH k m (dictionary ids key) id) (windowsH k m (dictionary ids key) p)).Nonempty ↔
      affordable (cost p (key id)) k := by
  rw [(indexed_substitution_terminal_coordinates k m (dictionary ids key) p hp id).1]
  have A : affordable (cost p (key id)) k ↔
      p.length ≤ (key id).length ∧ distance p ((key id).take p.length) ≤ k := by
    by_cases h : p.length ≤ (key id).length <;> simp [cost,h,affordable]
  rw [A]
  constructor
  · rintro ⟨s,h,rest⟩
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    cases e
    exact rest
  · exact fun rest => ⟨key id,List.mem_map.mpr ⟨id,hi,rfl⟩,rest⟩

theorem solution (ids : List ℕ) (unique : ids.Nodup) (live : Set ℕ) (left right : ℕ → Word)
    (m k : ℕ) (p q : Word) (hp : p.length ≤ m) (hq : q.length ≤ m) :
    (∀ id, id ∈ queryH ids live left right m k p q ↔
      id∈ids ∧ id∈live ∧ p.length ≤ (left id).length ∧ q.length ≤ (right id).length ∧
        distance p ((left id).take p.length) + distance q ((right id).take q.length) ≤ k) ∧
    (∀ i id, id∈live →
      let pts := planeH ids left right m k i
      RRValidFrom (active pts live) ((copyIndices pts id).map RROp.del) ∧
      ((copyIndices pts id).map RROp.del).foldl (fun (T : Set ℕ) op => op.apply T) (active pts live) =
        active pts (live \ {id})) ∧
    (∀ id, ∑ i ∈ Finset.range (k+1), (rowHits
      (coordsH i m (dictionary ids left) id) (coordsH (k-i) m (dictionary ids right) id)
      (windowsH i m (dictionary ids left) p) (windowsH (k-i) m (dictionary ids right) q)).card ≤ k+1) := by
  let L := dictionary ids left
  let R := dictionary ids right
  obtain ⟨exactSet,deletion,multiplicity,_⟩ := two_sided_terminal_reduction ids live k
    (fun i => coordsH i m L) (fun i => coordsH i m R) (fun i => windowsH i m L p) (fun i => windowsH i m R q)
    (fun id => cost p (left id)) (fun id => cost q (right id))
    (fun _ _ id hi => axis _ _ _ _ _ hp id hi) (fun _ _ id hi => axis _ _ _ _ _ hq id hi)
  refine ⟨?_,fun i id h => deletion (planeH ids left right m k i) id h,?_⟩
  · intro id
    refine (exactSet id).trans ?_
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    by_cases a : p.length ≤ (left id).length <;> by_cases b : q.length ≤ (right id).length <;>
      simp [cost,joint,a,b]
  · intro id
    have bound (z : Word) (key : ℕ → Word) (hz : z.length ≤ m) (i : ℕ) :
        (axisHits (coordsH i m (dictionary ids key) id) (windowsH i m (dictionary ids key) z)).card ≤ 1^i := by
      have h := (indexed_substitution_terminal_coordinates i m (dictionary ids key) z hz id).2.2
      have identity : (dictionary ids key).map Prod.fst=ids := by simp [dictionary,List.map_map,Function.comp_def]
      rw [identity] at h
      simpa using h.trans (List.nodup_iff_count_le_one.mp unique id)
    simpa [L,R] using multiplicity id 1 (fun i _ => bound p left hp i) (fun i _ => bound q right hq i)
