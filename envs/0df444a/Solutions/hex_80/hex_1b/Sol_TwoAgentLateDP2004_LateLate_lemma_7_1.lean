-- Prove2me | solution 1 for TwoAgentLateDP2004.LateLate.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:35:16.528271+00:00
-- url     : https://prove2.me/submissions/ae5bc7ef-2c08-48ca-8575-5ac845b603e3

import Mathlib
import Definitions.hex_6b.hex_c6.Def_TwoAgentLateDP2004_LateLate_Model

open TwoAgentLateDP2004.LateLate MooreLateJobs

namespace TwoAgentLateDP2004.LateLate.Aux

variable {n : ℕ}

lemma completionTime_eq_sum (p : Fin n → ℝ) {l : List (Fin n)} (hl : l.Nodup) (j : Fin n) :
    Shared.completionTime p l j = ∑ k ∈ (l.take (l.idxOf j + 1)).toFinset, p k := by
  rw [List.sum_toFinset _ ((List.take_sublist _ _).nodup hl)]
  rfl

lemma mem_take_of_idxOf_le {l : List (Fin n)} {k m : Fin n} (hk : k ∈ l)
    (h : l.idxOf k ≤ l.idxOf m) (hm : m ∈ l) : k ∈ l.take (l.idxOf m + 1) := by
  rw [List.mem_take_iff_getElem]
  have h1 := List.idxOf_lt_length_iff.mpr hk
  have h2 := List.idxOf_lt_length_iff.mpr hm
  exact ⟨l.idxOf k, by omega, List.getElem_idxOf h1⟩

lemma completionTime_append_left (p : Fin n → ℝ) {e l : List (Fin n)} {j : Fin n} (hj : j ∈ e) :
    Shared.completionTime p (e ++ l) j = Shared.completionTime p e j := by
  unfold Shared.completionTime Shared.completionAt
  rw [List.idxOf_append_of_mem hj, List.take_append_of_le_length]
  have := List.idxOf_lt_length_iff.mpr hj
  omega

lemma le_of_mem_take_idxOf (d : Fin n → ℝ) {e : List (Fin n)}
    (he : e.Pairwise (fun a b => d a ≤ d b)) {j k : Fin n} (hj : j ∈ e)
    (hk : k ∈ e.take (e.idxOf j + 1)) : d k ≤ d j := by
  rw [List.take_add_one, List.getElem?_idxOf hj] at hk
  have hp : (e.take (e.idxOf j) ++ [j]).Pairwise (fun a b => d a ≤ d b) := by
    have := he.sublist (List.take_sublist (e.idxOf j + 1) e)
    rwa [List.take_add_one, List.getElem?_idxOf hj] at this
  rw [List.pairwise_append] at hp
  simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hk
  rcases hk with hk | rfl
  · exact hp.2.2 k hk j (by simp)
  · exact le_rfl

end TwoAgentLateDP2004.LateLate.Aux

open TwoAgentLateDP2004.LateLate.Aux in
theorem solution {n : ℕ} (I : TwoAgentLateDP2004.LateLate.Input n) (Q : ℤ)
    (hf : ∃ s, TwoAgentLateDP2004.LateLate.Feasible I Q s) :
    ∃ s, TwoAgentLateDP2004.LateLate.Optimal I Q s ∧
      TwoAgentLateDP2004.LateLate.EarlyFirstEDD I s := by
  classical
  -- an optimal schedule exists
  have hA : ∃ m, ∃ s, Feasible I Q s ∧ lateCount I true s = m := by
    obtain ⟨s, hs⟩ := hf; exact ⟨_, s, hs, rfl⟩
  obtain ⟨s0, hs0, hs0m⟩ := Nat.find_spec hA
  have hopt0 : Optimal I Q s0 := ⟨hs0, fun t ht => by
    rw [hs0m]; exact Nat.find_min' hA ⟨t, ht, rfl⟩⟩
  -- among optimal schedules, one with fewest late jobs
  have hB : ∃ m, ∃ s, Optimal I Q s ∧ (NumLate.lateSet I.p I.d s).card = m :=
    ⟨_, s0, hopt0, rfl⟩
  obtain ⟨s, hs, hsm⟩ := Nat.find_spec hB
  have hmin : ∀ t, Optimal I Q t →
      (NumLate.lateSet I.p I.d s).card ≤ (NumLate.lateSet I.p I.d t).card := by
    intro t ht; rw [hsm]; exact Nat.find_min' hB ⟨t, ht, rfl⟩
  obtain ⟨⟨⟨hnd, hmem⟩, hQ⟩, hbest⟩ := hs
  -- split into early and late jobs, EDD-sort the early ones
  set early : Fin n → Bool := fun j => decide (Shared.completionTime I.p s j ≤ I.d j) with hearly
  set r : Fin n → Fin n → Prop := fun a b => I.d a ≤ I.d b with hr
  have : Std.Total r := ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin n) r := ⟨fun a b c => le_trans⟩
  set E := List.insertionSort r (s.filter early) with hE
  set L := s.filter (fun x => !early x) with hL
  have hperm : List.Perm (E ++ L) s :=
    ((List.perm_insertionSort r _).append_right L).trans (List.filter_append_perm early s)
  have hsortE : E.Pairwise r := List.pairwise_insertionSort r _
  have hndt : (E ++ L).Nodup := hperm.nodup_iff.mpr hnd
  have hEmem : ∀ j, j ∈ E ↔ j ∈ s ∧ Shared.completionTime I.p s j ≤ I.d j := by
    intro j; rw [hE, (List.perm_insertionSort r _).mem_iff, List.mem_filter, hearly]
    simp
  have hLmem : ∀ j, j ∈ L ↔ j ∈ s ∧ I.d j < Shared.completionTime I.p s j := by
    intro j; rw [hL, List.mem_filter, hearly]; simp
  -- Jackson: early jobs stay early
  have hEarly : ∀ j ∈ E, Shared.completionTime I.p (E ++ L) j ≤ I.d j := by
    intro j hj
    rw [completionTime_append_left _ hj,
      completionTime_eq_sum _ ((List.sublist_append_left E L).nodup hndt)]
    set S := (E.take (E.idxOf j + 1)).toFinset
    have hjS : j ∈ S := by
      rw [List.mem_toFinset]
      exact mem_take_of_idxOf_le hj le_rfl hj
    have hSE : ∀ k ∈ S, k ∈ E := fun k hk =>
      List.mem_of_mem_take (List.mem_toFinset.mp hk)
    obtain ⟨m, hmS, hmax⟩ := S.exists_max_image (fun k => s.idxOf k) ⟨j, hjS⟩
    have hmE := (hEmem m).mp (hSE m hmS)
    have hsub : S ⊆ (s.take (s.idxOf m + 1)).toFinset := by
      intro k hk
      rw [List.mem_toFinset]
      exact mem_take_of_idxOf_le ((hEmem k).mp (hSE k hk)).1 (hmax k hk) hmE.1
    calc ∑ k ∈ S, I.p k ≤ ∑ k ∈ (s.take (s.idxOf m + 1)).toFinset, I.p k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => I.p_nonneg k)
      _ = Shared.completionTime I.p s m := (completionTime_eq_sum _ hnd m).symm
      _ ≤ I.d m := hmE.2
      _ ≤ I.d j := le_of_mem_take_idxOf I.d hsortE hj (List.mem_toFinset.mp hmS)
  -- late set can only shrink
  have hsubLate : NumLate.lateSet I.p I.d (E ++ L) ⊆ NumLate.lateSet I.p I.d s := by
    intro j hj
    simp only [NumLate.lateSet, Finset.mem_filter, List.mem_toFinset] at hj ⊢
    rcases List.mem_append.mp hj.1 with h | h
    · exact absurd (hEarly j h) (not_le.mpr hj.2)
    · exact (hLmem j).mp h
  have hcount : ∀ a, lateCount I a (E ++ L) ≤ lateCount I a s := fun a =>
    Finset.card_le_card (Finset.filter_subset_filter _ hsubLate)
  have hoptT : Optimal I Q (E ++ L) := by
    refine ⟨⟨⟨hndt, fun x => ?_⟩, le_trans (by exact_mod_cast hcount false) hQ⟩,
      fun t ht => (hcount true).trans (hbest t ht)⟩
    rw [hperm.mem_iff]; exact hmem x
  have heq : NumLate.lateSet I.p I.d (E ++ L) = NumLate.lateSet I.p I.d s :=
    Finset.eq_of_subset_of_card_le hsubLate (hmin _ hoptT)
  refine ⟨E ++ L, hoptT, E, L, rfl, hEarly, fun j hj => ?_, hsortE⟩
  have : j ∈ NumLate.lateSet I.p I.d (E ++ L) := by
    rw [heq]
    simp only [NumLate.lateSet, Finset.mem_filter, List.mem_toFinset]
    exact (hLmem j).mp hj
  simp only [NumLate.lateSet, Finset.mem_filter, List.mem_toFinset] at this
  exact this.2
