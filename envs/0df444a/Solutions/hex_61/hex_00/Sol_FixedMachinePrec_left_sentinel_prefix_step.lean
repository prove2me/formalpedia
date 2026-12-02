-- Prove2me | solution 1 for FixedMachinePrec.left_sentinel_prefix_step
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:55:23.486404+00:00
-- url     : https://prove2.me/submissions/5e6665d7-f3d4-4c79-b310-1070b74a987d

import Mathlib
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator
import Theorems.hex_1c.hex_2d.Thm_FixedMachinePrec_corollary_7_5
import Theorems.hex_64.hex_15.Thm_FixedMachinePrec_lemma_7_3
import Theorems.hex_a0.hex_58.Thm_FixedMachinePrec_replace_middle_block
import Theorems.hex_b1.hex_6d.Thm_FixedMachinePrec_full_schedule_open_gap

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




private theorem full_count {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : W.card = m*S.length := by
  obtain ⟨hslot,hdis,hu,horder⟩ := hs
  clear horder
  rw [← hu]; clear hu
  induction S with
  | nil => simp
  | cons a s ih =>
    have hd := List.pairwise_cons.mp hdis
    have dj : Disjoint a (s.foldr (· ∪ ·) ∅) := by
      have aux (l : List (Finset (Fin N))) (h : ∀ b ∈ l, Disjoint a b) : Disjoint a (l.foldr (· ∪ ·) ∅) := by
        induction l with
        | nil => simp
        | cons b l ih => simp [h b (by simp),ih (fun c hc => h c (by simp [hc]))]
      exact aux _ hd.1
    simp only [List.foldr_cons,Finset.card_union_of_disjoint dj,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [(hslot a (by simp)).1,ih (fun b hb => hslot b (by simp [hb])) hd.2,Nat.add_comm]


set_option maxHeartbeats 2000000 in
theorem solution {N m : ℕ} (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (P : List (Finset (Fin N))) (B : Finset (Fin N)) (R : List (Finset (Fin N)))
    (whole : IsFullSchedule prec m Finset.univ (P ++ B :: R)) (W : Finset (Fin N)) (localP : IsFullSchedule prec m W P) (big : m<W.card) :
    ∃ S c, IsFullSchedule prec m W S ∧ IsFullSchedule prec m Finset.univ (S ++ B :: R) ∧
      Separates prec S (W ∩ predCone prec B) c ∧ Separates (fun x y => prec y x) S.reverse (W \ (W ∩ predCone prec B)) (S.length+1-c) ∧
      let C := S.getD (c-1) ∅
      let V := slotsBetween S 0 c
      predCone prec B ⊆ W ∧ V = predCone prec C ∪ (predCone prec B \ weakSuccCone prec C) ∧
      S.take (c-1) ++ C :: S.drop c = S ∧ IsFullSchedule prec m V (S.take (c-1)) ∧ V.card < W.card ∧
      (V.Nonempty → V.card ≤ m → V.card=m ∧ IsAntichainSet prec V) := by
  let I := W ∩ predCone prec B
  have ideal : IsIdealIn prec W I := by
    refine ⟨Finset.inter_subset_left,?_⟩; intro y hy x hx hxy
    obtain ⟨z,hz,hyz⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    exact Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,hp.2 _ _ _ hxy hyz⟩⟩
  obtain ⟨S,hs,c,sep⟩ := (corollary_7_5 m hm prec hp W (Finset.card_pos.mp (by omega))).2 ⟨P,localP⟩ I ideal
  obtain ⟨lo,hi⟩ : 1 ≤ c ∧ c ≤ S.length := ⟨sep.2.1,sep.2.2.1⟩
  have comp : IsFullSchedule prec m Finset.univ (S ++ B :: R) := by
    have h := replace_middle_block m prec Finset.univ W [] P (B::R) S (by simpa using whole) localP.2.2.1 hs
    simpa only [List.nil_append] using h
  have sep' := lemma_7_3 m hm prec hp W S hs (List.ne_nil_of_length_pos (by omega)) I (predCone prec B) c sep (Finset.inter_comm ..)
  let C := S.getD (c-1) ∅
  let V := slotsBetween S 0 c
  have ci : c-1 < S.length := by omega
  have cz : C=S[c-1] := by simp [C,List.getD_eq_getElem?_getD,ci]
  have dom : unionSlots S=W := hs.2.2.1
  have all (x : Fin N) : ∃ (i : ℕ) (hi : i < (S++B::R).length), x ∈ (S++B::R)[i] :=
    location (s := S++B::R) (x := x) (by rw [show unionSlots (S++B::R)=Finset.univ from comp.2.2.1];simp)
  have subset {j} (jb : j ≤ S.length) (jl : j < (S++B::R).length) : predCone prec ((S++B::R)[j]) ⊆ W := by
    intro x hx; obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨i,il,xi⟩ := all x; have ij := comp.2.2.2 i j il jl x y xi hy hxy
    have is' := ij.trans_le jb
    exact dom ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem is',by simpa only [List.getElem_append_left is'] using xi⟩
  have pb : predCone prec B ⊆ W := by simpa using subset (j := S.length) le_rfl (by simp)
  have pc : predCone prec C ⊆ W := by
    have jl : c-1 < (S++B::R).length := by simp;omega
    have hc : (S++B::R)[c-1] = C := (List.getElem_append_left ci).trans cz.symm
    rw [← hc]; exact subset ci.le jl
  have eq := sep'.1
  change V = W ∩ (predCone prec C ∪ (predCone prec B \ weakSuccCone prec C)) at eq
  rw [Finset.inter_eq_right.mpr (Finset.union_subset pc (Finset.sdiff_subset.trans pb))] at eq
  have split : S.take (c-1) ++ C :: S.drop c = S := by
    rw [cz,← List.singleton_append,← List.append_assoc,← List.take_succ_eq_append_getElem ci,Nat.sub_add_cancel lo,List.take_append_drop]
  obtain ⟨feas,card,terminal⟩ := full_schedule_open_gap prec W S hs 0 c lo (by omega)
  have count := full_count hs
  have less : c-1 < S.length := by omega
  refine ⟨S,c,hs,comp,sep,sep'.2.1,pb,eq,split,by simpa only [List.drop_zero,Nat.sub_zero] using feas,?_,terminal⟩
  rw [show V.card=m*(c-1) by simpa only [Nat.sub_zero] using card,count];exact Nat.mul_lt_mul_of_pos_left less (by omega)
