-- Prove2me | solution 1 for FixedMachinePrec.reversed_ranked_suffix_schedule
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:26:34.353611+00:00
-- url     : https://prove2.me/submissions/8e14f861-1af7-48f2-8bbf-59345debd7a4

import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator
import Theorems.hex_69.hex_6f.Thm_FixedMachinePrec_restricted_rank_separator_marks
import Theorems.hex_a0.hex_58.Thm_FixedMachinePrec_replace_middle_block

open FixedMachinePrec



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



private def beforeSlot {N} (p : Fin N → Fin N → Prop) (a b : Finset (Fin N)) :=
  Disjoint a b ∧ ∀ x ∈ a, ∀ y ∈ b, ¬p y x

private theorem full_iff {N m} {p : Fin N → Fin N → Prop} {W S} : IsFullSchedule p m W S ↔
    (∀ a ∈ S, a.card = m ∧ IsAntichainSet p a) ∧ S.Pairwise (beforeSlot p) ∧ unionSlots S = W := by
  constructor
  · rintro ⟨hslots,hd,hu,ho⟩
    refine ⟨hslots,List.pairwise_iff_getElem.mpr ?_,hu⟩
    intro i j hi hj hij
    exact ⟨List.pairwise_iff_getElem.mp hd i j hi hj hij,fun x hx y hy hp => hij.asymm (ho j i hj hi y x hy hx hp)⟩
  · rintro ⟨hslots,hw,hu⟩
    refine ⟨hslots,hw.imp (fun h => h.1),hu,?_⟩
    intro i j hi hj x y hx hy hxy
    by_contra! rev
    rcases rev.eq_or_lt with e | e
    · subst j; exact (hslots _ (List.getElem_mem hi)).2 _ hx _ hy hxy
    · exact (List.pairwise_iff_getElem.mp hw j i hj hi e).2 y hy x hx hxy

private theorem union_mem {N} (S : List (Finset (Fin N))) (x) : x ∈ unionSlots S ↔ ∃ a ∈ S, x ∈ a := by
  unfold unionSlots; induction S with | nil => simp | cons a s ih => simp [ih]

private theorem reverse_full {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : IsFullSchedule (fun x y => p y x) m W S.reverse := by
  obtain ⟨slots,order,cover⟩ := full_iff.mp hs
  apply full_iff.mpr
  refine ⟨?_,List.pairwise_reverse.mpr (order.imp ?_),?_⟩
  · intro A hA; obtain ⟨card,anti⟩ := slots A (List.mem_reverse.mp hA);exact ⟨card,fun x hx y hy => anti y hy x hx⟩
  · intro a b h;exact ⟨h.1.symm,fun x hx y hy => h.2 y hy x hx⟩
  · rw [← cover];ext x;simp only [union_mem,List.mem_reverse]

set_option maxHeartbeats 1600000 in
theorem solution {N : ℕ} (m : ℕ) (hm : 3 ≤ m) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (W I : Finset (Fin N)) (S : List (Finset (Fin N))) (hs : IsFullSchedule p m W S) (c : ℕ) (sep : Separates p S I c) :
    let rev := fun x y => p y x
    let rr := fun x => N+1-rank x
    let E := unionSlots (S.drop c)
    let K := E ∩ (W \ I)
    ∃ U marks last, (∃ A B, A.toFinset=K ∧ B.toFinset=E \ K ∧ A.Pairwise (fun x y => rr x < rr y) ∧ B.Pairwise (fun x y => rr x < rr y) ∧ IsPriorityList rev E (A++B) ∧ IsNormalized rev m E (A++B) U) ∧ IsFullSchedule rev m E U ∧ U.length = (S.drop c).length ∧
      IsFullSchedule p m W (S.take c ++ U.reverse) ∧
      slotsBetween (S.take c ++ U.reverse) 0 c = slotsBetween S 0 c ∧
      let sep' := fun L t => if t=0 then L=∅ else Separates rev U L t
      (0::marks).Pairwise (· < ·) ∧ (0::marks).getLast? = some last ∧ sep' K last ∧
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ U.length ∧ ∃ k ≤ N, Separates rev U (K.filter fun x => rr x ≤ k) t) ∧
      (0::marks).IsChain (fun a b => ∃ k ≤ N, let L := K.filter fun x => rr x ≤ k
        sep' L a ∧ sep' L b ∧ ∃ e ∈ U.getD (b-1) ∅, ∀ y ∈ E \ L, ¬rev y e) := by
  classical
  let rev := fun x y => p y x
  let rr := fun x => N+1-rank x
  let E := unionSlots (S.drop c)
  let K := E ∩ (W \ I)
  have sub : E ⊆ W := by
    intro x hx;obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp hx
    exact (show unionSlots S=W from hs.2.2.1) ▸ (union_mem _ _).mpr ⟨B,(List.drop_sublist _ _).subset hB,xb⟩
  have ideal : IsIdealIn rev E K := by
    refine ⟨Finset.inter_subset_left,?_⟩
    rintro y hy x hx hyx
    obtain ⟨_,ny⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2
    apply Finset.mem_inter.mpr;refine ⟨hx,Finset.mem_sdiff.mpr ⟨sub hx,?_⟩⟩
    exact fun xi => ny (sep.1.2 x xi y (by rw [show unionSlots S=W from hs.2.2.1];exact sub (Finset.mem_inter.mp hy).1) hyx)
  have subFull : IsFullSchedule p m E (S.drop c) := by
    obtain ⟨slots,order,_⟩ := full_iff.mp hs
    exact full_iff.mpr ⟨fun A h => slots A ((List.drop_sublist _ _).subset h),order.drop,rfl⟩
  have rtop : IsTopoRank rev rr := by
    refine ⟨fun x => ?_,?_,?_⟩
    · have := hr.1 x;dsimp [rr];omega
    · intro x y eq;apply hr.2.1;change N+1-rank x=N+1-rank y at eq;have := hr.1 x;have := hr.1 y;omega
    · intro x y e; have lt := hr.2.2 y x e;have := hr.1 x;have := hr.1 y;dsimp [rr];omega
  have rp : IsStrictOrder' rev := ⟨hp.1,fun _ _ _ h1 h2 => hp.2 _ _ _ h2 h1⟩
  obtain ⟨pri,U,marks,last,⟨A,B,rfl,aset,bset,sa,sb⟩,hpri,hz,walk⟩ := restricted_rank_separator_marks m hm rev rp rr rtop E K ideal ⟨_,reverse_full subFull⟩
  have len := (full_count hz.1).symm.trans (full_count subFull)
  have eq : U.length = (S.drop c).length := Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) len
  have rf := reverse_full hz.1
  have newFull : IsFullSchedule p m W (S.take c ++ U.reverse) := by
    have h := replace_middle_block m p W E (S.take c) (S.drop c) [] U.reverse (by simpa using hs) rfl rf
    simpa using h
  have cut : slotsBetween (S.take c ++ U.reverse) 0 c = slotsBetween S 0 c := by
    ext x;simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
    have cc := sep.2.2.1
    constructor <;> rintro ⟨j,⟨hj,lo,hi⟩,hx⟩
    · have jc : j < (S.take c).length := by simp;omega
      refine ⟨j,⟨by omega,lo,hi⟩,?_⟩
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left jc,show j < S.length by omega,List.getElem?_eq_getElem jc] using hx
    · have jc : j < (S.take c).length := by simp;omega
      refine ⟨j,⟨by simp;omega,lo,hi⟩,?_⟩
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left jc,hj,List.getElem?_eq_getElem jc] using hx
  exact ⟨U,marks,last,⟨A,B,aset,bset,sa,sb,hpri,hz⟩,hz.1,eq,newFull,cut,walk⟩
