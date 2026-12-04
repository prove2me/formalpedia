-- Prove2me | solution 1 for FixedMachinePrec.grouped_strict_child_bounds
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-04T13:54:55.946705+00:00
-- url     : https://prove2.me/submissions/d56d5f8e-d6c0-4aa9-bd27-1a46b062b5ac

import Definitions.hex_ff.hex_0d.Def_FixedMachinePrec_EntryBirthGroups
import Theorems.hex_52.hex_22.Thm_FixedMachinePrec_birth_group_update_bound

namespace FixedMachinePrec

private def extra {α : Type*} (groups : List (List α)) : ℕ :=
  (groups.map fun B => B.length-1).sum

private theorem refinement_extra {α : Type*} {old retained : List (List α)}
    (h : List.Forall₂ (fun B A => B.length ≤ A.length) retained old) :
    extra retained ≤ extra old := by
  induction h with
  | nil => simp [extra]
  | cons h rest ih =>
    simp only [extra,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (Nat.sub_le_sub_right h 1) ih

private theorem sublist_extra {α : Type*} {old retained : List (List α)}
    (h : retained.Sublist old) : extra retained ≤ extra old := by
  induction h with
  | slnil => simp [extra]
  | cons a h ih =>
    simp only [extra,List.map_cons,List.sum_cons]
    exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a h ih =>
    simp only [extra,List.map_cons,List.sum_cons]
    exact Nat.add_le_add_left ih _

private theorem entry_estimate {α : Type*} (groups : List (List α)) :
    groups.flatten.length ≤ groups.length + extra groups := by
  induction groups with
  | nil => simp [extra]
  | cons B rest ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,
      extra,List.map_cons,List.sum_cons] at *
    omega

/-- The extra-entry budget is preserved by every finite genuine update chain.
Consequently, a bound of m-1 birth groups gives at most m entries, without
assuming the desired block-shape invariant at the final node. -/
theorem recursive_entry_budget {α : Type*} (root : α) (groups : List (List α))
    (path : Relation.ReflTransGen EntryGroupStep [[root]] groups) :
    extra groups ≤ 1 ∧ ∀ m : ℕ, 1 ≤ m → groups.length ≤ m-1 →
      groups.flatten.length ≤ m := by
  have invariant : ∀ blocks : List (List α),
      Relation.ReflTransGen EntryGroupStep [[root]] blocks → extra blocks ≤ 1 := by
    intro blocks history
    induction history with
    | refl => simp [extra]
    | @tail a b history step ih =>
      rcases step with ⟨pair,size,sub⟩ | ⟨retained,fresh,refines,size,sub⟩
      · have le := sublist_extra sub
        change extra b ≤ pair.length-1 at le
        omega
      · have le := sublist_extra sub
        have old := refinement_extra refines
        have ex : extra (retained ++ [fresh]) = extra retained + (fresh.length-1) := by
          simp [extra,List.map_append,List.sum_append]
        rw [ex] at le
        omega
  have bound := invariant groups path
  refine ⟨bound,?_⟩
  intro m hm count
  have estimate := entry_estimate groups
  omega

private theorem project_prune {N : ℕ} (V : Finset (Fin N))
    (groups : List (List (Finset (Fin N)))) :
    (pruneEntryGroups V groups).map entryUnion =
      pruneBirthGroups V (groups.map entryUnion) := by
  induction groups with
  | nil => rfl
  | cons B rest ih =>
    by_cases hit : (entryUnion B ∩ V).Nonempty <;>
      simp [pruneEntryGroups,pruneBirthGroups,List.filter_cons,hit] at * <;>
      exact ih

private theorem project_refinement {N : ℕ} {p : Fin N → Fin N → Prop}
    {old retained : List (List (Finset (Fin N)))}
    (h : List.Forall₂ (fun B A => B.length ≤ A.length ∧
      entryUnion B ⊆ entryUnion A ∧ BirthGroupUpset p (entryUnion B)) retained old) :
    BirthGroupRefinement p (retained.map entryUnion) (old.map entryUnion) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h rest ih => exact List.Forall₂.cons h.2 ih

private theorem grouped_semantic_step {N : ℕ} {p : Fin N → Fin N → Prop}
    {a b : Finset (Fin N) × List (List (Finset (Fin N)))} (h : GroupedBirthStep p a b) :
    BirthGroupStep p (a.1,a.2.map entryUnion) (b.1,b.2.map entryUnion) := by
  cases h with
  | switch W V old pair inside size up =>
    simpa only [project_prune,List.map_cons,List.map_nil] using
      BirthGroupStep.switch W V (entryUnion pair) (old.map entryUnion) inside up
  | carry W V P J old retained inside refines cover fresh up =>
    have envelope : ∀ B ∈ old.map entryUnion, B ∩ W ⊆ P := by
      intro B hb
      obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hb
      exact cover A ha
    simpa [project_prune,List.map_append,entryUnion] using
      BirthGroupStep.carry W V P J (old.map entryUnion) (retained.map entryUnion)
        inside (project_refinement refines) envelope fresh up

private theorem grouped_entry_step {N : ℕ} {p : Fin N → Fin N → Prop}
    {a b : Finset (Fin N) × List (List (Finset (Fin N)))} (h : GroupedBirthStep p a b) :
    EntryGroupStep a.2 b.2 := by
  cases h with
  | switch W V old pair inside size up =>
    exact Or.inl ⟨pair,size,List.filter_sublist⟩
  | carry W V P J old retained inside refines cover fresh up =>
    exact Or.inr ⟨retained,[J],refines.imp (fun B A h => h.1),by simp,List.filter_sublist⟩

/-- A single annotated path supplies both group semantics and entry metadata.
Neither conclusion assumes the desired disjointness or shape at the final node. -/
theorem grouped_paths_preserve_both_invariants {N : ℕ}
    (p : Fin N → Fin N → Prop) (W₀ J₀ : Finset (Fin N))
    (W : Finset (Fin N)) (groups : List (List (Finset (Fin N))))
    (path : Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) (W,groups)) :
    Relation.ReflTransGen (BirthGroupStep p)
      (W₀,pruneBirthGroups W₀ [J₀]) (W,groups.map entryUnion) ∧
    Relation.ReflTransGen EntryGroupStep [[J₀]] groups := by
  have lift : ∀ s, Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) s →
      Relation.ReflTransGen (BirthGroupStep p)
        (W₀,pruneBirthGroups W₀ [J₀]) (s.1,s.2.map entryUnion) ∧
      Relation.ReflTransGen EntryGroupStep [[J₀]] s.2 := by
    intro s history
    induction history with
    | refl =>
      constructor
      · simpa [project_prune,entryUnion] using
          (Relation.ReflTransGen.refl : Relation.ReflTransGen (BirthGroupStep p)
            (W₀,pruneBirthGroups W₀ [J₀]) (W₀,pruneBirthGroups W₀ [J₀]))
      · exact Relation.ReflTransGen.single (Or.inl ⟨[J₀],by simp,List.filter_sublist⟩)
    | tail history step ih =>
      exact ⟨ih.1.tail (grouped_semantic_step step),ih.2.tail (grouped_entry_step step)⟩
  exact lift (W,groups) path

end FixedMachinePrec

open FixedMachinePrec

theorem solution {N : ℕ} (p : Fin N → Fin N → Prop)
    (W₀ J₀ W V L Z P J : Finset (Fin N))
    (rootUp : BirthGroupUpset p J₀)
    (groups retained : List (List (Finset (Fin N))))
    (path : Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) (W,groups))
    (refines : List.Forall₂ (fun B A => B.length ≤ A.length ∧
      entryUnion B ⊆ entryUnion A ∧ BirthGroupUpset p (entryUnion B)) retained groups)
    (inside : V ⊆ W) (cover : ∀ B ∈ groups, entryUnion B ∩ W ⊆ P)
    (fresh : Disjoint J P) (up : BirthGroupUpset p J)
    (m : ℕ) (hm : 1 ≤ m) (domain : Z ⊆ W) (size : Z.card = m)
    (high : ∀ B ∈ retained ++ [[J]], ∀ x ∈ entryUnion B ∩ V, x ∉ L)
    (reach : ∀ x ∈ V \ L, ∃ y ∈ Z, p x y)
    (spare : ∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e) :
    (retained.map entryUnion ++ [J]).Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)) ∧
    (pruneEntryGroups V (retained ++ [[J]])).length ≤ m-1 ∧
    (pruneEntryGroups V (retained ++ [[J]])).flatten.length ≤ m := by
  obtain ⟨semantic,entries⟩ := grouped_paths_preserve_both_invariants p W₀ J₀ W groups path
  have envelope : ∀ B ∈ groups.map entryUnion, B ∩ W ⊆ P := by
    intro B hb
    obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hb
    exact cover A ha
  have allHigh : ∀ B ∈ retained.map entryUnion ++ [J], ∀ x ∈ B ∩ V, x ∉ L := by
    intro B hb x hx
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hb
      exact high A (List.mem_append_left _ ha) x hx
    · have eq : B = J := List.mem_singleton.mp hb
      subst B
      exact high [J] (by simp) x (by simpa [entryUnion] using hx)
  have charge := (birth_group_update_bound p W₀ J₀ rootUp W (groups.map entryUnion) semantic).2.2.2
    (retained.map entryUnion) P J V L Z m (project_refinement refines)
    envelope fresh up inside domain size allHigh reach spare
  have projection : (pruneEntryGroups V (retained ++ [[J]])).map entryUnion =
      pruneBirthGroups V (retained.map entryUnion ++ [J]) := by
    simpa [List.map_append,entryUnion] using project_prune V (retained ++ [[J]])
  have count : (pruneEntryGroups V (retained ++ [[J]])).length ≤ m-1 := by
    simpa only [← projection,List.length_map] using charge.2
  have next := GroupedBirthStep.carry W V P J groups retained inside refines cover fresh up
  have entryPath := entries.tail (grouped_entry_step next)
  exact ⟨charge.1,count,(recursive_entry_budget J₀ _ entryPath).2 m hm count⟩

