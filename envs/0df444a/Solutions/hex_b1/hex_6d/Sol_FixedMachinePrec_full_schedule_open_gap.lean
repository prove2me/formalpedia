-- Prove2me | solution 1 for FixedMachinePrec.full_schedule_open_gap
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:37:12.823379+00:00
-- url     : https://prove2.me/submissions/03af836e-6407-45e5-8c4c-3f889087c860

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator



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


set_option maxHeartbeats 1600000 in
theorem solution {N m : ℕ} (p : Fin N → Fin N → Prop) (W : Finset (Fin N)) (S : List (Finset (Fin N)))
    (hs : IsFullSchedule p m W S) (a b : ℕ) (hab : a < b) (hb : b ≤ S.length+1) :
    let V := slotsBetween S a b
    let l := (S.drop a).take (b-1-a)
    IsFullSchedule p m V l ∧ V.card = m*(b-1-a) ∧ (V.Nonempty → V.card ≤ m → V.card=m ∧ IsAntichainSet p V) := by
  let Z := (S.drop a).take (b-1-a)
  have mid : unionSlots Z = slotsBetween S a b := by
    ext x; rw [union_mem]; simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨A,hA,hx⟩; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hA
      have len : j < min (b-1-a) (S.length-a) := by simpa [Z] using hj
      refine ⟨a+j,⟨by omega,by omega,by omega⟩,?_⟩
      simpa [Z,List.getD_eq_getElem?_getD,show a+j < S.length by omega] using hx
    · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
      have hj : i-a < Z.length := by simp [Z];omega
      refine ⟨Z[i-a],List.getElem_mem hj,?_⟩
      simpa [Z,show a+(i-a) = i by omega,List.getD_eq_getElem?_getD,hi] using hx
  have sub := (List.take_sublist (b-1-a) (S.drop a)).trans (List.drop_sublist a S)
  have feas : IsFullSchedule p m (slotsBetween S a b) Z := by
    refine ⟨fun B h => hs.1 B (sub.subset h),hs.2.1.drop.take,mid,?_⟩
    intro i j hi hj x y hx hy xy
    change i < ((S.drop a).take (b-1-a)).length at hi
    change j < ((S.drop a).take (b-1-a)).length at hj
    have il : a+i < S.length := by simp only [List.length_take,List.length_drop,lt_min_iff] at hi;omega
    have jl : a+j < S.length := by simp only [List.length_take,List.length_drop,lt_min_iff] at hj;omega
    have lt := hs.2.2.2 _ _ il jl x y (by simpa [Z] using hx) (by simpa [Z] using hy) xy
    omega
  have len : Z.length=b-1-a := by simp [Z];omega
  have count := full_count feas
  refine ⟨feas,len ▸ count,?_⟩
  intro ne cap
  have pos := Finset.card_pos.mpr ne
  have size : Z.length=1 := by
    by_contra neq
    rcases Nat.eq_zero_or_pos Z.length with h|h
    · rw [h,Nat.mul_zero] at count;omega
    · have two : 2 ≤ Z.length := by omega
      have cap' := Nat.mul_le_mul_left m two
      omega
  have member : ∃ B, Z=[B] := by
    cases e : Z with
    | nil => rw [e] at size;contradiction
    | cons B l =>
      rw [e,List.length_cons] at size
      have el : l=[] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨B,by rw [el]⟩
  obtain ⟨B,e⟩ := member;have cov := feas.2.2.1;rw [e] at cov;simp at cov
  have hz := (feas.1 B (by simp [e])).2
  exact ⟨by simpa [size] using count,cov ▸ hz⟩
