-- Prove2me | solution 1 for P06_ExactFourMinimumAddedClauses
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:20:35.195134+00:00
-- url     : https://prove2.me/submissions/4e57274d-a241-436a-80f5-972f38dfee31

import Definitions.hex_e5.hex_3a.Def_P06_MinimumAddedClausesModel
import Theorems.hex_eb.hex_7c.Thm_P06_GlobalExactFourMinimumPreservesIPS

namespace MinimumAddedClauses
open SmallFresh OriginalCNF

local instance : LawfulBEq (Sum Nat Nat) where
  eq_of_beq := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (eq_of_beq (α := Nat) h)
      | inr j => contradiction
    | inr i =>
      cases b with
      | inl j => contradiction
      | inr j => exact congrArg Sum.inr (eq_of_beq (α := Nat) h)
  rfl := by
    intro a
    cases a with
    | inl i | inr i => exact BEq.rfl (a := i)

private theorem count_over (s : Finset Variable) (xs : List Variable)
    (cover : ∀ x ∈ xs, x ∈ s) : (∑ x ∈ s, xs.count x) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := cover x (by simp)
    have ht := ih (fun y hy => cover y (List.mem_cons_of_mem _ hy))
    simp [List.count_cons, Finset.sum_add_distrib, ht, hx]

private theorem sum_entries (ds : List Nat) :
    (∑ i ∈ Finset.range ds.length, ds[i]?.getD 0) = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [Finset.sum_range_succ', ih, Nat.add_comm]

theorem incidence {ds : List Nat} {g k : Nat} {cs : Family}
    (h : ProfileFamily ds g k cs) : 3 * cs.length = ds.sum + 4 * g := by
  let vars := (Finset.range ds.length).disjSum (Finset.range g)
  have cover : ∀ x ∈ cs.flatten, x ∈ vars := by
    intro x hx
    have hp := List.count_pos_iff.mpr hx
    cases x with
    | inl i =>
      rw [h.2.2.2] at hp
      simp only [vars, Finset.inl_mem_disjSum, Finset.mem_range]
      by_contra! hi
      simp [List.getElem?_eq_none hi] at hp
    | inr j =>
      rw [h.2.2.1] at hp
      simp only [vars, Finset.inr_mem_disjSum, Finset.mem_range]
      split at hp <;> omega
  have width : cs.map List.length = cs.map (fun _ => 3) :=
    List.map_congr_left fun _ hc => (h.2.1 _ hc).1
  have total := count_over vars cs.flatten cover
  unfold vars at total
  rw [Finset.sum_disjSum, List.length_flatten, width] at total
  have fresh : (∑ j ∈ Finset.range g, cs.flatten.count (.inr j)) = g * 4 := by
    calc
      _ = ∑ _j ∈ Finset.range g, 4 := Finset.sum_congr rfl fun j hj =>
        (h.2.2.1 j).trans (if_pos (Finset.mem_range.mp hj))
      _ = _ := by simp
  rw [fresh] at total
  simpa [h.2.2.2, sum_entries, List.map_const', Nat.mul_comm] using total.symm

private theorem optimum (ds : List Nat) :
    (∃ cs, ProfileFamily ds (fullMinimum ds) (minimumClauses ds) cs ∧
      FreshCovered (fullMinimum ds) cs ∧ ExtendsAll cs ∧ SatEquivalent cs ∧
      IPSInvariant (fullMinimum ds) cs) ∧
    ∀ g k cs, ProfileFamily ds g k cs → FreshCovered g cs →
      minimumClauses ds ≤ cs.length ∧ (cs.length = minimumClauses ds ↔ g = fullMinimum ds) ∧
      Tradeoff ds g cs.length := by
  obtain ⟨⟨k, cs, hp, rest⟩, lower⟩ := P06_GlobalExactFourMinimumPreservesIPS ds
  have base := incidence hp
  have hk : k = minimumClauses ds := by
    unfold minimumClauses
    have := hp.1
    omega
  subst k
  refine ⟨⟨cs, hp, rest⟩, ?_⟩
  intro g k other ho hc
  have := lower g k other ho hc
  have mass := incidence ho
  rw [hp.1] at base
  exact ⟨by omega, by omega, (g - fullMinimum ds) / 3, by omega, by omega⟩

end MinimumAddedClauses

open MinimumAddedClauses OriginalCNF

theorem solution : MinimumAddedClauses.Statement := by
  refine ⟨fun _ _ _ _ h => incidence h, optimum, ?_⟩
  intro n f
  obtain ⟨⟨cs, hp, hc, _, _, hips⟩, lower⟩ := optimum (deficits f)
  have len : (positive cs).length = minimumClauses (deficits f) := by
    simpa [positive] using hp.1
  refine ⟨⟨cs, ?_, len, hips⟩, ?_⟩
  · have erase : EraseSigns (positive cs) = cs := by
      simp [EraseSigns, positive, Function.comp_def]
    unfold SignedCompetitor
    rw [erase, len]
    exact ⟨hp, hc⟩
  · intro g other h
    simpa only [EraseSigns, List.length_map] using
      lower g other.length (EraseSigns other) h.1 h.2

#print axioms solution
