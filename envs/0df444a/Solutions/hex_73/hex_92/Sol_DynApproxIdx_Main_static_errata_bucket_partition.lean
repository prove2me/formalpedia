-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_bucket_partition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:02:50.429528+00:00
-- url     : https://prove2.me/submissions/72534f9d-2528-47f6-ad4c-990a846fbfed

import Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets
import Theorems.hex_2a.hex_45.Thm_DynApproxIdx_Main_ordered_errata_group_routing
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting

private theorem gather_ok (tag : Entry → ℕ) (xs : List Entry)
    (ord : xs.Pairwise fun x y => tag x ≤ tag y) :
    let bs := gather tag xs
    bs.flatMap Prod.snd=xs ∧ (bs.Pairwise fun x y => x.1 < y.1) ∧
    ∀ b∈bs, b.2≠[] ∧ ∀ x∈b.2, tag x=b.1 := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    obtain ⟨lx,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨e,sorted,elem⟩ := ih tail
    cases bq : gather tag xs with
    | nil =>
      simp only [bq,List.flatMap_nil] at e
      simp [gather,←e];grind
    | cons b bs =>
      rw [bq] at e sorted elem
      obtain ⟨later,bs_ord⟩ := List.pairwise_cons.mp sorted
      obtain ⟨ne,same⟩ := elem b (.head _)
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
      have lower : tag x ≤ b.1 := by
        rw [←same y hy]
        apply lx
        rw [←e]
        exact List.mem_flatMap.mpr ⟨b,.head _,hy⟩
      rcases b with ⟨j,es⟩
      by_cases h : tag x=j
      · simp only [gather,bq,h,if_true,List.flatMap_cons] at ⊢ e
        refine ⟨by rw [←e];rfl,List.pairwise_cons.mpr ⟨later,bs_ord⟩,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|inbs
        · exact ⟨by simp,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ h) (same y)⟩
        · exact elem z (.tail _ inbs)
      · simp only [gather,bq,h,if_false]
        refine ⟨by simpa using congrArg (List.cons x) e,?_,?_⟩
        · refine List.pairwise_cons.mpr ⟨?_,sorted⟩
          intro z hz
          have lt : tag x < j := lt_of_le_of_ne lower h
          rcases List.mem_cons.mp hz with rfl|hb
          · exact lt
          · exact lt.trans (later _ hb)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hb
          · simp
          · exact elem z hb

private theorem bins_ok (tag : Entry → ℕ) (xs : List Entry) :
    let bs := bins tag xs
    (bs.flatMap Prod.snd).Perm xs ∧ (bs.Pairwise fun x y => x.1 < y.1) ∧
    ∀ b∈bs, b.2≠[] ∧ ∀ x∈b.2, tag x=b.1 := by
  let le (a b : Entry) := decide (tag a ≤ tag b)
  have so := List.pairwise_mergeSort (le:=le) (by intro a b c;simpa only [le,decide_eq_true_eq] using (le_trans : tag a ≤ tag b → tag b ≤ tag c → tag a ≤ tag c))
        (by intro a b;simpa [le] using le_total (tag a) (tag b)) xs
  have ⟨e,ord,mem⟩ := gather_ok tag (xs.mergeSort le) (by simpa only [le,decide_eq_true_eq] using so)
  exact ⟨e ▸ List.mergeSort_perm xs le,ord,mem⟩

private theorem lookup_exact (bs : List Bucket) (ord : bs.Pairwise fun x y => x.1 < y.1) :
    ∀ b∈bs, contentsOf bs b.1=b.2 := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · simp [contentsOf,List.lookup]
    · have ne := (head b h).ne
      have no : (b.1 == a.1)=false := beq_eq_false_iff_ne.mpr (Ne.symm ne)
      simpa only [contentsOf,List.lookup,no] using ih tail b h

private theorem grouped_all (bs : List Bucket) (ord : bs.Pairwise fun x y => x.1 < y.1) :
    grouped bs (weights bs)=bs.flatMap Prod.snd := by
  simp only [grouped,weights,List.flatMap_map]
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (lookup_exact bs ord))
theorem solution (xs : List Entry) (tag : Entry → ℕ) (q : ℕ) :
    let bs := bins tag xs
    let r := splitAt bs q
    (grouped bs (r.lower.flatMap members) ++ grouped bs r.equal.toList ++ grouped bs (r.upper.flatMap members)).Perm xs ∧
    (∀ x∈grouped bs (r.lower.flatMap members), tag x < q) ∧
    (∀ x∈grouped bs r.equal.toList, tag x=q) ∧
    (∀ x∈grouped bs (r.upper.flatMap members), q < tag x) ∧
    r.lower.length + r.upper.length ≤ 2*r.steps ∧
    (∀ i∈r.equal.toList, (contentsOf bs i.1).length*2^r.steps ≤ 2*xs.length) ∧
    2^r.steps ≤ max 1 (2*xs.length) := by
  let bs := bins tag xs
  let r := splitAt bs q
  obtain ⟨perm,ord,labels⟩ := bins_ok tag xs
  have pos (i : Item) (hi : i∈weights bs) : 0 < i.2 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff.mpr (labels b hb).1
  have sord : (weights bs).Pairwise fun i j => i.1 < j.1 :=
    List.pairwise_map.mpr ord
  have mass_eq : mass (weights bs)=xs.length := by
    rw [←perm.length_eq,List.length_flatMap]
    simp [weights,mass,List.map_map,Function.comp_def,bs]
  obtain ⟨parts,low,equ,high,cnt,exactBound,global⟩ := DynApproxIdx.Main.ordered_errata_group_routing (weights bs) pos sord q
  change r.lower.flatMap members ++ r.equal.toList ++ r.upper.flatMap members=weights bs at parts
  have label (i : Item) (hi : i∈weights bs) :
      (contentsOf bs i.1).length=i.2 ∧ ∀ x∈contentsOf bs i.1, tag x=i.1 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    simp only [lookup_exact bs ord b hb]
    exact ⟨trivial,(labels b hb).2⟩
  have transfer (items : List Item) (sub : ∀ i∈items, i∈weights bs) (P : ℕ → Prop) (h : ∀ i∈items, P i.1) :
      ∀ x∈grouped bs items, P (tag x) := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := List.mem_flatMap.mp hx
    rw [(label i (sub i hi)).2 x xi]
    exact h i hi
  have subl (i : Item) (h : i∈r.lower.flatMap members) : i∈weights bs := by rw [←parts];simp [h]
  have sube (i : Item) (h : i∈r.equal.toList) : i∈weights bs := by rw [←parts];simp [h]
  have subr (i : Item) (h : i∈r.upper.flatMap members) : i∈weights bs := by rw [←parts];simp [h]
  refine ⟨?_,transfer _ subl (fun x => x<q) low,transfer _ sube (fun x => x=q) equ,transfer _ subr (fun x => q<x) high,cnt,?_,by rwa [←mass_eq]⟩
  · have all := congrArg (grouped bs) parts
    rw [grouped_all bs ord] at all
    simp only [grouped,List.flatMap_append] at all
    exact all ▸ perm
  · intro i hi
    rw [(label i (sube i hi)).1,←mass_eq]
    exact exactBound i hi
