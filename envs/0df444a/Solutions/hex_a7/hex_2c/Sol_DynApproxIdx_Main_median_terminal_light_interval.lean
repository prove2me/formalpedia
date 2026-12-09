-- Prove2me | solution 1 for DynApproxIdx.Main.median_terminal_light_interval
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:20:06.19421+00:00
-- url     : https://prove2.me/submissions/8b9a8dd3-ea09-45d3-8e1e-40ce375aed2f

import Definitions.hex_2c.hex_f9.Def_DynApproxIdx_Main_MedianReference
import Theorems.hex_94.hex_6b.Thm_DynApproxIdx_Main_ordered_terminal_prefix_range
open DynApproxIdx.Main DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.MedianReference
open DynApproxIdx.Main.TerminalPrefixSearch

private theorem divergence (s p : Word) (h : lcp s p < p.length) :
    ¬p.take (lcp s p+1) <+: s := by
  induction s generalizing p with
  | nil => cases p <;> simp [lcp] at *
  | cons x s ih =>
    cases p with
    | nil => simp at h
    | cons y p =>
      by_cases eq : x=y
      · subst y
        simpa [lcp,Nat.add_comm 1] using ih p (by simp [lcp] at h;omega)
      · simp [lcp,eq,Ne.symm eq]

theorem solution (keys : List Word) (p : Word)
    (sorted : ∀ i j (hi : i<keys.length) (hj : j<keys.length), i≤j → keys[i]≤keys[j])
    (diff : lcp (pivot keys) p < p.length) :
    let query := offPrefix keys p
    let lo := run false query keys
    let hi := run true query keys
    (∀ i (valid : i < keys.length), (lo.1 ≤ i ∧ i < hi.1) ↔ query <+: keys[i]) ∧
    2*(hi.1-lo.1) ≤ keys.length ∧ (lo.1 ≥ keys.length/2+1 ∨ hi.1 ≤ keys.length/2) ∧
    (keys ≠ [] → pivot keys ∈ keys) := by
  let query := offPrefix keys p
  let a := (run false query keys).1
  let b := (run true query keys).1
  obtain ⟨le,fit,exactRange,_⟩ := ordered_terminal_prefix_range query keys sorted
  change a≤b at le
  change b≤keys.length at fit
  have side : a ≥ keys.length/2+1 ∨ b≤keys.length/2 := by
    by_cases empty : keys=[]
    · simp [empty] at fit ⊢;omega
    · have h : keys.length/2 < keys.length := by have := List.length_pos_iff.mpr empty;omega
      have off := divergence (pivot keys) p diff
      have ne : ¬query <+: keys[keys.length/2] := by
        simpa [offPrefix,pivot,List.getElem?_eq_getElem h,query] using off
      have bad := fun hmem => ne ((exactRange _ h).mp hmem)
      change ¬(a≤keys.length/2 ∧ keys.length/2 < b) at bad
      omega
  refine ⟨exactRange,by change 2*(b-a)≤keys.length;omega,side,?_⟩
  intro non
  have h : keys.length/2 < keys.length := by have := List.length_pos_iff.mpr non;omega
  simp [pivot,List.getElem?_eq_getElem h]
