-- Prove2me | solution 1 for FixedMachinePrec.center_prefix_global_description
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T15:22:46.10492+00:00
-- url     : https://prove2.me/submissions/2816d47d-14be-43f3-a32a-3cd023e80c8f

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_64.hex_15.Thm_FixedMachinePrec_lemma_7_3

open FixedMachinePrec

private theorem union_mem {N} (s : List (Finset (Fin N))) (x) : x ∈ unionSlots s ↔ ∃ A ∈ s, x ∈ A := by
  unfold unionSlots; induction s with | nil => simp | cons A s ih => simp [ih]

private theorem slot_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {i} (hi : i < s.length) {x} (hx : x ∈ s[i]) : localTime s x = i+1 := by
  unfold localTime
  congr 1
  apply (List.findIdx_eq hi).mpr
  refine ⟨decide_eq_true hx,?_⟩
  intro j hj; simp only [decide_eq_false_iff_not]
  exact fun h => Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hd j i (hj.trans hi) hi hj) h hx

private theorem location {N} {s : List (Finset (Fin N))} {x} (hx : x ∈ unionSlots s) :
    ∃ (i : ℕ) (hi : i < s.length), x ∈ s[i] := by
  obtain ⟨A,hA,hx⟩ := (union_mem _ _).mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨i,hi,hx⟩

private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩



set_option maxHeartbeats 1600000 in
theorem solution {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hm : 3 ≤ m) (hp : IsStrictOrder' p)
    (S : List (Finset (Fin N))) (Z : Finset (Fin N)) (W : Finset (Fin N)) (c : ℕ)
    (hs : IsFullSchedule p m W S) (whole : IsFullSchedule p m Finset.univ (S++[Z])) (cover : W=Finset.univ \ Z)
    (sep : Separates p S (W ∩ predCone p Z) c) :
    let C := S.getD (c-1) ∅
    let A := slotsBetween S 0 c
    A = predCone p C ∪ (predCone p Z \ weakSuccCone p C) ∧ IsFullSchedule p m A (S.take (c-1)) ∧
    (∀ x ∈ A, x ∉ W ∩ predCone p Z → x ∈ predCone p C):= by
  let C := S.getD (c-1) ∅
  let A := slotsBetween S 0 c
  have lo := sep.2.1; have hi := sep.2.2.1
  have idx : c-1 < S.length := by omega
  have center : C=S[c-1] := by simp [C,List.getD_eq_getElem?_getD,idx]
  have hu : unionSlots S = W := hs.2.2.1
  have anti := (whole.1 Z (by simp)).2
  have predZ : predCone p Z ⊆ W := by
    intro x hx;rw [cover];obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hz => anti x hz y hy hxy⟩
  have predC : predCone p C ⊆ W := by
    intro x hx; rw [cover]; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro xz;obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp hx).2
    have first : S.length < (S++[Z]).length := by simp
    have second : c-1 < (S++[Z]).length := by simp;omega
    have zlast : (S++[Z])[S.length] = Z := by simp
    have ycen : (S++[Z])[c-1] = C := by rw [List.getElem_append_left idx,center]
    have lt := whole.2.2.2 _ _ first second x y (by rw [zlast]; exact xz) (by rw [ycen]; exact hy) hxy;omega
  have pref := (lemma_7_3 m hm p hp W S hs (List.ne_nil_of_length_pos (by omega)) _ (predCone p Z) c sep (Finset.inter_comm ..)).1
  have eq : A = predCone p C ∪ (predCone p Z \ weakSuccCone p C) := by
    change A = W ∩ (predCone p C ∪ (predCone p Z \ weakSuccCone p C)) at pref
    rw [pref];apply Finset.inter_eq_right.mpr
    exact Finset.union_subset predC (Finset.sdiff_subset.trans predZ)
  refine ⟨eq,?_,?_⟩
  · let P := S.take (c-1)
    have union : unionSlots P = A := by
      ext x; rw [union_mem];simp only [A,slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
      constructor
      · rintro ⟨B,hB,hx⟩;obtain ⟨i,ih,rfl⟩ := List.mem_iff_getElem.mp hB
        have he : i < min (c-1) S.length := by simpa [P] using ih
        have il : i<S.length := by omega
        exact ⟨i,⟨il,by omega,by omega⟩,by simpa [P,List.getD_eq_getElem?_getD,il] using hx⟩
      · rintro ⟨i,⟨il,_,ic⟩,hx⟩
        have ih : i<P.length := by simp [P];omega
        exact ⟨_,List.getElem_mem ih,by simpa [P,List.getD_eq_getElem?_getD,il] using hx⟩
    refine ⟨fun B h => hs.1 B ((List.take_sublist _ _).subset h),hs.2.1.take,union,?_⟩
    intro i j il jl x y hx hy hxy
    simp only [List.length_take,lt_min_iff] at il jl
    exact hs.2.2.2 i j il.2 jl.2 x y (by simpa using hx) (by simpa using hy) hxy
  · intro x hx hnot
    change x ∈ A at hx;rw [eq] at hx;rcases Finset.mem_union.mp hx with pred|d
    · exact pred
    · have hz := (Finset.mem_sdiff.mp d).1;exact False.elim (hnot (Finset.mem_inter.mpr ⟨predZ hz,hz⟩))
