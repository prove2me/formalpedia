-- Prove2me | solution 1 for ssc_ham_flood_closure
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:16.845269+00:00
-- url     : https://prove2.me/submissions/b921f3f0-a8af-4537-aff3-4de11401b387

import Definitions.hex_31.hex_0d.Def_SscHamDecision

open Ssc Ssc.HamCuts

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (e : V→V→Bool) (root : V) (v : V) :
    v ∈ flood e root (Fintype.card V) ↔ Relation.EqvGen (fun x y=>e x y=true) root v := by
  let f := flood e root
  have grows (i) : f i ⊆ f (i+1) := Finset.subset_union_left
  have size (i) (diff : f (i+1) ≠ f i) : i+1≤(f i).card := by
    induction i with
    | zero => simp [f,flood]
    | succ k ih =>
      have prev : f (k+1)≠f k := fun eq => diff (congrArg (expand e) eq)
      have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows k,Ne.symm prev⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) strict)
  let N := Fintype.card V
  have stable : f (N+1)=f N := by
    by_contra bad
    exact Nat.not_succ_le_self _ ((size N bad).trans (Finset.card_le_univ _))
  have base (k) : root∈f k := by
    induction k with
    | zero => simp [f,flood]
    | succ k ih => exact grows k ih
  have sound (k) {y} (hy : y∈f k) : Relation.EqvGen (fun x y=>e x y=true) root y := by
    induction k generalizing y with
    | zero =>
      have eq : y=root := by simpa [f,flood] using hy
      subst y; exact .refl _
    | succ k ih =>
      rcases Finset.mem_union.mp hy with prev | next
      · exact ih prev
      · obtain ⟨x,hx,hxy|hyx⟩ := (Finset.mem_filter.mp next).2
        · exact .trans _ _ _ (ih hx) (.rel _ _ hxy)
        · exact .trans _ _ _ (ih hx) (.symm _ _ (.rel _ _ hyx))
  have closed {x y} (hx : x∈f N) (adj : e x y=true ∨ e y x=true) : y∈f N := by
    rw [←stable]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,adj⟩)
  have follows {x y} (walk : Relation.EqvGen (fun a b=>e a b=true) x y) : x∈f N ↔ y∈f N := by
    induction walk with
    | rel x y h => exact ⟨fun a=>closed a (Or.inl h),fun b=>closed b (Or.inr h)⟩
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ x y => exact x.trans y
  exact ⟨sound N,fun h=>(follows h).mp (base N)⟩
