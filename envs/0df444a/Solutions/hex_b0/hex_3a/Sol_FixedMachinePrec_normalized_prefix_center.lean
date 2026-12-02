-- Prove2me | solution 1 for FixedMachinePrec.normalized_prefix_center
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T13:48:00.526845+00:00
-- url     : https://prove2.me/submissions/17eaca19-2a28-43b5-afc1-21082e7bccaf

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_1b.hex_f8.Thm_FixedMachinePrec_normalized_prefix_separator
import Theorems.hex_64.hex_15.Thm_FixedMachinePrec_lemma_7_3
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


private theorem normalized_exists {N} (p : Fin N → Fin N → Prop) (m : ℕ) (U : Finset (Fin N)) (pri : List (Fin N))
    (hm : 3 ≤ m) (hf : ∃ S, IsFullSchedule p m U S) : ∃ S, IsNormalized p m U pri S := by
  classical
  let enum := ((Finset.range (U.card+1)).biUnion fun n => (Finset.univ : Finset (Fin n → Finset (Fin N))).image List.ofFn).filter (IsFullSchedule p m U)
  have mem (S) (hs : IsFullSchedule p m U S) : S ∈ enum := by
    have h := full_count hs
    have hlen : S.length < U.card+1 := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨S.length,Finset.mem_range.mpr hlen,Finset.mem_image.mpr ⟨S.get,Finset.mem_univ _,by simp⟩⟩,hs⟩
  obtain ⟨S,hs⟩ := hf
  obtain ⟨Z,hZ,hmin⟩ := Finset.exists_min_image enum (priEnc pri) ⟨S,mem S hs⟩
  exact ⟨Z,(Finset.mem_filter.mp hZ).2,fun T hT => hmin T (mem T hT)⟩


private theorem ranked_list {N} (p : Fin N → Fin N → Prop) (rank : Fin N → ℕ) (hr : IsTopoRank p rank) :
    ∃ pri : List (Fin N), pri.Nodup ∧ (∀ x, x ∈ pri) ∧ pri.Pairwise (fun x y => rank x < rank y) := by
  let f (x : Fin N) : Fin N := ⟨rank x - 1,by have := hr.1 x;omega⟩
  have inj : Function.Injective f := by
    intro x y e;apply hr.2.1;have h := congrArg Fin.val e; change rank x - 1 = rank y - 1 at h;have := hr.1 x;have := hr.1 y;omega
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  let pri := List.ofFn e.symm
  have hd : pri.Nodup := List.nodup_ofFn_ofInjective e.symm.injective
  have mem (x : Fin N) : x ∈ pri := List.mem_ofFn.mpr ⟨e x,e.symm_apply_apply x⟩
  have index (x : Fin N) : pri.idxOf x = rank x-1 := by
    have hi : (e x).val < pri.length := by simpa [pri] using (e x).isLt
    have he : pri[(e x).val] = x := by simp [pri]
    have eq := hd.idxOf_getElem _ hi
    rw [he] at eq;exact eq
  refine ⟨pri,hd,mem,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  have ei := index pri[i]; have ej := index pri[j]
  rw [hd.idxOf_getElem i hi] at ei; rw [hd.idxOf_getElem j hj] at ej
  have := hr.1 pri[i];have := hr.1 pri[j];omega

theorem solution {N : ℕ} (m : ℕ) (hm : 3 ≤ m) (p : Fin N → Fin N → Prop) [DecidableRel p]
    (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank) (S : List (Finset (Fin N)))
    (hS : IsFullSchedule p m Finset.univ S) (many : 3 ≤ S.length) :
    let V := slotsBetween S 0 S.length
    let Z := S.getD (S.length-1) ∅
    let I := V ∩ predCone p Z
    ∃ (U : List (Finset (Fin N))) (A B : List (Fin N)) (c : ℕ),
      IsPriorityList p V (A++B) ∧ A.toFinset = I ∧ B.toFinset = V \ I ∧
      A.Pairwise (fun x y => rank x < rank y) ∧ B.Pairwise (fun x y => rank x < rank y) ∧
      IsNormalized p m V (A++B) U ∧ IsFullSchedule p m Finset.univ (U++[Z]) ∧
      Separates p U I c ∧ Separates (fun x y => p y x) U.reverse (V \ I) (U.length+1-c) := by
  classical
  let V := slotsBetween S 0 S.length
  let Z := S.getD (S.length-1) ∅
  let I := V ∩ predCone p Z
  let P := S.take (S.length-1)
  have lastIdx : S.length-1 < S.length := by omega
  have splitS : P++[Z] = S := by
    change S.take (S.length-1) ++ [S.getD (S.length-1) ∅] = _
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lastIdx];change S.take _ ++ [S[S.length-1]] = _
    rw [← List.take_succ_eq_append_getElem lastIdx,Nat.sub_add_cancel (by omega),List.take_length]
  have eq : unionSlots P=V := by
    ext x;rw [union_mem,between_mem hS.2.1]
    constructor
    · rintro ⟨C,mem,xc⟩;obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
      have ilt : i < min (S.length-1) S.length := by simpa [P] using hi
      have hi' : i<S.length := by omega
      have hxi : x ∈ S[i] := by simpa [P] using xc
      exact ⟨(union_mem S x).mpr ⟨_,List.getElem_mem hi',hxi⟩,by simp [localTime],by rw [slot_time hS.2.1 hi' hxi];omega⟩
    · rintro ⟨mem,_,ht⟩; obtain ⟨i,hi,xi⟩ := location mem
      have e := slot_time hS.2.1 hi xi;have hip : i<P.length := by simp [P];omega
      exact ⟨_,List.getElem_mem hip,by simpa [P] using xi⟩
  have feas : IsFullSchedule p m V P := by
    refine ⟨fun C h => hS.1 C ((List.take_sublist _ _).subset h),hS.2.1.take,eq,?_⟩
    intro i j hi hj x y hx hy hxy;have hi' : i<S.length := by have := List.length_take_le (S.length-1) S;change i<(S.take _).length at hi;omega
    have hj' : j<S.length := by have := List.length_take_le (S.length-1) S;change j<(S.take _).length at hj;omega
    exact hS.2.2.2 i j hi' hj' x y (by simpa [P] using hx) (by simpa [P] using hy) hxy
  have hI : IsIdealIn p V I := by
    refine ⟨Finset.inter_subset_left,?_⟩; intro y hy x hx hxy
    obtain ⟨z,hz,hyz⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    exact Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,hp.2 _ _ _ hxy hyz⟩⟩
  obtain ⟨L,hd,hmem,ranked⟩ := ranked_list p rank hr
  have sorted : L.Pairwise (fun x y => ¬p y x) := ranked.imp (fun h hrev => h.asymm (hr.2.2 _ _ hrev))
  let A := L.filter fun x => decide (x ∈ I)
  let B := L.filter fun x => decide (x ∈ V \ I)
  have setA : A.toFinset = I := by ext x; simp [A,hmem]
  have setB : B.toFinset = V \ I := by ext x; simp [B,hmem]
  have disj (x) (hx : x ∈ A) (hy : x ∈ B) : False := (Finset.mem_sdiff.mp (setB ▸ List.mem_toFinset.mpr hy)).2 (setA ▸ List.mem_toFinset.mpr hx)
  have hdA : A.Nodup := hd.filter _
  have hdB : B.Nodup := hd.filter _
  have hall : (A ++ B).toFinset = V := by rw [List.toFinset_append,setA,setB]; ext x; simp; have := @hI.1 x;tauto
  have hab : (A++B).Pairwise (fun x y => ¬p y x) := by
    refine List.pairwise_append.mpr ⟨sorted.filter _,sorted.filter _,?_⟩
    intro x hx y hy h
    have hiy := Finset.mem_sdiff.mp (setB ▸ List.mem_toFinset.mpr hy)
    exact hiy.2 (hI.2 x (setA ▸ List.mem_toFinset.mpr hx) y hiy.1 h)
  have hprior : IsPriorityList p V (A++B) := by
    refine ⟨List.nodup_append.mpr ⟨hdA,hdB,by grind⟩,hall,?_⟩
    intro x hx y hy hxy
    let P := A++B
    have hx' : x ∈ P := List.mem_toFinset.mp (hall ▸ hx)
    have hy' : y ∈ P := List.mem_toFinset.mp (hall ▸ hy)
    have ix := List.idxOf_lt_length_of_mem hx'
    have iy := List.idxOf_lt_length_of_mem hy'
    change P.idxOf x < P.idxOf y
    by_contra! rev
    rcases rev.eq_or_lt with e | e
    · have h : x = y := by
        have ex := List.getElem_idxOf ix
        simp only [← e] at ex
        exact ex.symm.trans (List.getElem_idxOf iy)
      exact hp.1 y (h ▸ hxy)
    · have h := List.pairwise_iff_getElem.mp hab _ _ iy ix e
      change ¬p P[P.idxOf x] P[P.idxOf y] at h
      rw [List.getElem_idxOf,List.getElem_idxOf] at h
      exact h hxy
  have first : priorityPrefix (A++B) I.card = I := by unfold priorityPrefix;rw [← setA,List.toFinset_card_of_nodup hdA,List.take_left]
  obtain ⟨U,norm⟩ := normalized_exists p m V (A++B) hm ⟨P,feas⟩
  have plen : 0 < P.length := by simp [P];omega
  have vne : V.Nonempty := by apply Finset.card_pos.mp;rw [full_count feas];positivity
  obtain ⟨c,sep⟩ := normalized_prefix_separator m p hm hp V vne (A++B) hprior U norm I.card (Finset.card_le_card hI.1)
  rw [first] at sep
  have une : U ≠ [] := by rintro rfl;have := norm.1.2.2.1;exact vne.ne_empty this.symm
  have dual := (lemma_7_3 m hm p hp V U norm.1 une I I c sep (Finset.inter_eq_left.mpr hI.1)).2.1
  have complete := replace_middle_block m p Finset.univ V [] P [Z] U (by simpa only [List.nil_append,splitS] using hS) eq norm.1
  exact ⟨U,A,B,c,hprior,setA,setB,ranked.filter _,ranked.filter _,norm,by simpa only [List.nil_append] using complete,sep,dual⟩
