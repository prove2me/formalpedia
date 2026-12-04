-- Prove2me | solution 1 for FixedMachinePrec.birth_group_update_bound
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-03T15:31:14.453901+00:00
-- url     : https://prove2.me/submissions/bbf3000e-aa7e-45da-a9fa-94c4d3adf38b

import Definitions.hex_5d.hex_c4.Def_FixedMachinePrec_BirthGroups
import Theorems.hex_15.hex_06.Thm_FixedMachinePrec_spare_slot_group_bound

open FixedMachinePrec

private theorem refine_apart {N : ℕ} {p : Fin N → Fin N → Prop}
    {old retained : List (Finset (Fin N))} {W : Finset (Fin N)}
    (refines : BirthGroupRefinement p retained old)
    (apart : old.Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W))) :
    retained.Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)) ∧
      (∀ B ∈ retained, BirthGroupUpset p B) ∧
      (∀ B ∈ retained, ∃ A ∈ old, B ⊆ A) := by
  induction refines with
  | nil => simp
  | @cons B A retained old rel rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    obtain ⟨dis,up,origin⟩ := ih tail
    refine ⟨List.pairwise_cons.mpr ⟨?_,dis⟩,?_,?_⟩
    · intro C hc
      obtain ⟨D,hd,cd⟩ := origin C hc
      exact (head D hd).mono
        (fun x hx => Finset.mem_inter.mpr ⟨rel.1 (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
        (fun x hx => Finset.mem_inter.mpr ⟨cd (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
    · intro C hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact rel.2
      · exact up C hc
    · intro C hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨A,by simp,rel.1⟩
      · obtain ⟨D,hd,cd⟩ := origin C hc
        exact ⟨D,by simp [hd],cd⟩

private theorem updated_apart {N : ℕ} {p : Fin N → Fin N → Prop}
    {old retained : List (Finset (Fin N))} {W P J : Finset (Fin N)}
    (refines : BirthGroupRefinement p retained old)
    (apart : old.Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)))
    (cover : ∀ B ∈ old, B ∩ W ⊆ P) (fresh : Disjoint J P)
    (up : BirthGroupUpset p J) :
    (retained ++ [J]).Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)) ∧
      (∀ B ∈ retained ++ [J], BirthGroupUpset p B) := by
  obtain ⟨dis,ups,origin⟩ := refine_apart refines apart
  refine ⟨List.pairwise_append.mpr ⟨dis,by simp,?_⟩,?_⟩
  · intro B hb C hc
    obtain rfl := List.mem_singleton.mp hc
    obtain ⟨A,ha,sub⟩ := origin B hb
    exact fresh.symm.mono
      (fun x hx => cover A ha (Finset.mem_inter.mpr ⟨sub (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩))
      Finset.inter_subset_left
  · intro B hb
    rcases List.mem_append.mp hb with hb | hb
    · exact ups B hb
    · obtain rfl := List.mem_singleton.mp hb
      exact up

private theorem prune_invariant {N : ℕ} {p : Fin N → Fin N → Prop}
    {W V : Finset (Fin N)} {groups : List (Finset (Fin N))}
    (inside : V ⊆ W)
    (apart : groups.Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)))
    (up : ∀ B ∈ groups, BirthGroupUpset p B) :
    (pruneBirthGroups V groups).Pairwise (fun A B => Disjoint (A ∩ V) (B ∩ V)) ∧
      (∀ B ∈ pruneBirthGroups V groups, BirthGroupUpset p B) ∧
      (∀ B ∈ pruneBirthGroups V groups, (B ∩ V).Nonempty) := by
  have sub : (pruneBirthGroups V groups).Sublist groups := List.filter_sublist
  refine ⟨(apart.sublist sub).imp (fun h => h.mono
    (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, inside (Finset.mem_inter.mp hx).2⟩)
    (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, inside (Finset.mem_inter.mp hx).2⟩)),?_,?_⟩
  · intro B hb
    exact up B (sub.subset hb)
  · intro B hb
    exact of_decide_eq_true (List.mem_filter.mp hb).2

/-- Birth-group separation persists along arbitrary finite carry/switch paths.
The second conclusion bounds a strict-step child's retained groups on its
actual endpoint slot, using disjointness on the parent before pruning. -/
theorem solution {N : ℕ} (p : Fin N → Fin N → Prop)
    (W₀ J₀ : Finset (Fin N)) (rootUp : BirthGroupUpset p J₀)
    (W : Finset (Fin N)) (groups : List (Finset (Fin N)))
    (path : Relation.ReflTransGen (BirthGroupStep p)
      (W₀, pruneBirthGroups W₀ [J₀]) (W, groups)) :
    groups.Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)) ∧
    (∀ B ∈ groups, BirthGroupUpset p B) ∧
    (∀ B ∈ groups, (B ∩ W).Nonempty) ∧
    ∀ (retained : List (Finset (Fin N))) (P J V L Z : Finset (Fin N)) (m : ℕ),
      BirthGroupRefinement p retained groups →
      (∀ B ∈ groups, B ∩ W ⊆ P) → Disjoint J P → BirthGroupUpset p J →
      V ⊆ W → Z ⊆ W → Z.card = m →
      (∀ B ∈ retained ++ [J], ∀ x ∈ B ∩ V, x ∉ L) →
      (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) →
      (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e) →
      (retained ++ [J]).Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)) ∧
      (pruneBirthGroups V (retained ++ [J])).length ≤ m-1 := by
  classical
  have inv : ∀ s, Relation.ReflTransGen (BirthGroupStep p)
      (W₀, pruneBirthGroups W₀ [J₀]) s →
      s.2.Pairwise (fun A B => Disjoint (A ∩ s.1) (B ∩ s.1)) ∧
      (∀ B ∈ s.2, BirthGroupUpset p B) ∧
      (∀ B ∈ s.2, (B ∩ s.1).Nonempty) := by
    intro s hs
    induction hs with
    | refl =>
      exact prune_invariant (p := p) (groups := [J₀]) (Finset.Subset.refl W₀) (by simp)
        (by simpa using rootUp)
    | @tail a b reach step ih =>
      cases step with
      | switch W V J old inside up =>
        exact prune_invariant (p := p) (groups := [J]) inside (by simp) (by simpa using up)
      | carry W V P J old retained inside refines cover apart up =>
        obtain ⟨dis,ups⟩ := updated_apart refines ih.1 cover apart up
        exact prune_invariant inside dis ups
  obtain ⟨dis,ups,live⟩ := inv (W,groups) path
  refine ⟨dis,ups,live,?_⟩
  intro retained P J V L Z m refines cover fresh up inside domain size high reach spare
  obtain ⟨parentDis,parentUp⟩ := updated_apart refines dis cover fresh up
  refine ⟨parentDis,?_⟩
  let kept := pruneBirthGroups V (retained ++ [J])
  have sub : kept.Sublist (retained ++ [J]) := List.filter_sublist
  have keptDis := parentDis.sublist sub
  let G (i : Fin kept.length) := kept[i.val]
  apply spare_slot_group_bound p W L V Z G size domain inside
  · intro i
    have hb : G i ∈ kept := List.getElem_mem i.isLt
    obtain ⟨x,hx⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
    exact ⟨x,(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hx).1,
      high (G i) (sub.subset hb) x hx⟩
  · exact reach
  · intro i x hx y hxy
    exact parentUp (G i) (sub.subset (List.getElem_mem i.isLt)) x hx y hxy
  · intro i j ne
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with lt | lt
    · exact List.pairwise_iff_getElem.mp keptDis _ _ i.isLt j.isLt lt
    · exact (List.pairwise_iff_getElem.mp keptDis _ _ j.isLt i.isLt lt).symm
  · exact spare
