-- Prove2me | solution 1 for FixedMachinePrec.combine_two_pass_marks
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T08:56:38.83374+00:00
-- url     : https://prove2.me/submissions/4c00e720-b582-45f4-a238-72291ce9f3b1

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_68.hex_b3.Thm_FixedMachinePrec_reversed_ranked_suffix_schedule

open FixedMachinePrec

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

private theorem prefix_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) (r x) :
    x ∈ slotsBetween s 0 r ↔ x ∈ unionSlots s ∧ localTime s x < r := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,_,hlt⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ hlt⟩
  · rintro ⟨hu,ht⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,by omega,slot_time hd hi hx ▸ ht⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩

private theorem reversed_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {x} (hx : x ∈ unionSlots s) :
    localTime s.reverse x + localTime s x = s.length + 1 := by
  obtain ⟨i,hi,hx⟩ := location hx
  have hr : s.reverse.Pairwise Disjoint := List.pairwise_reverse.mpr (hd.imp fun h => h.symm)
  have hj : s.length-1-i < s.reverse.length := by simp;omega
  have he : s.length-1-(s.length-1-i) = i := by omega
  have hy : x ∈ s.reverse[s.length-1-i] := by simpa only [List.getElem_reverse,he] using hx
  rw [slot_time hr hj hy,slot_time hd hi hx]; omega


private theorem schedule_inc {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) {x y} (hx : x ∈ W) (hy : y ∈ W) (h : p x y) : localTime S x < localTime S y := by
  have dom : unionSlots S=W := hs.2.2.1
  obtain ⟨i,hi,xi⟩ := location (dom ▸ hx);obtain ⟨j,hj,yj⟩ := location (dom ▸ hy)
  rw [slot_time hs.2.1 hi xi,slot_time hs.2.1 hj yj];exact Nat.succ_lt_succ (hs.2.2.2 _ _ hi hj _ _ xi yj h)


set_option maxHeartbeats 2000000 in
theorem solution {N m : ℕ} (mpos : 3 ≤ m) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (W H : Finset (Fin N)) (V : List (Finset (Fin N))) (full : IsFullSchedule p m W V) (kept : List ℕ) (v : ℕ)
    (sorted : (0::kept).Pairwise (· < ·)) (last : (0::kept).getLast?=some v) (vm : v∈kept) (sep : Separates p V (W∩H) v) :
    let rev := fun x y => p y x
    let rr := fun x => N+1-rank x
    let E := unionSlots (V.drop v)
    let K := E \ H
    ∃ U newMarks endPos, IsFullSchedule rev m E U ∧ U.length = V.length-v ∧
      (∃ X Y, X.toFinset=K ∧ Y.toFinset=E \ K ∧ X.Pairwise (fun x y => rr x<rr y) ∧ Y.Pairwise (fun x y => rr x<rr y) ∧ IsPriorityList rev E (X++Y) ∧ IsNormalized rev m E (X++Y) U) ∧
      (0::newMarks).Pairwise (· < ·) ∧ (0::newMarks).getLast?=some endPos ∧
      let localSep := fun L t => if t=0 then L=∅ else Separates rev U L t
      localSep K endPos ∧ (0::newMarks).IsChain (fun a b => ∃ k ≤ N, let L := K.filter fun x => rr x ≤ k
        localSep L a ∧ localSep L b ∧ ∃ e ∈ U.getD (b-1) ∅, ∀ y ∈ E \ L, ¬rev y e) ∧
      let s := U ++ (V.take v).reverse
      let reflect := fun j => V.length+1-j
      let ts := newMarks ++ kept.reverse.map reflect
      IsFullSchedule rev m W s ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ j∈ts, 1 ≤ j ∧ j ≤ s.length) ∧
      (∀ j∈kept, reflect j∈ts ∧ slotsBetween s 0 (reflect j)=slotsBetween V.reverse 0 (reflect j)) ∧
      (∀ j∈newMarks, 1 ≤ j ∧ j ≤ U.length ∧ ∃ k ≤ N,
        Separates rev U (K.filter fun x => rr x ≤ k) j ∧
        (∀ x∈W, localTime s x<j → x∉((Finset.univ \ H) ∩ (Finset.univ.filter fun y => rr y ≤ k)) → x∈predCone rev (U.getD (j-1) ∅)) ∧
        (∀ x∈W, j<localTime s x → localTime s x<reflect v → x∈((Finset.univ \ H) ∩ (Finset.univ.filter fun y => rr y ≤ k)) → x∈succCone rev (U.getD (j-1) ∅))) ∧
      (∀ x∈W, reflect v ≤ localTime s x → x∉H → x∈weakSuccCone rev (V.getD (v-1) ∅)) ∧
      (∀ x∈weakSuccCone rev (V.getD (v-1) ∅), x∈W → reflect v ≤ localTime s x) := by
  classical
  let rev := fun x y => p y x
  let rr := fun x => N+1-rank x
  let E := unionSlots (V.drop v)
  let K := E \ H
  obtain ⟨U,ms,ep,priority,hU,len,feas,_,order,ending,ex,localMarks,edges⟩ := reversed_ranked_suffix_schedule m mpos p hp rank hr W (W∩H) V full v sep
  let cut := V.take v
  let S := cut++U.reverse
  let s := U++cut.reverse
  let r (j : ℕ) := V.length+1-j
  let marks := ms++kept.reverse.map r
  have sub : E⊆W := by
    intro x hx;obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp hx;exact (show unionSlots V=W from full.2.2.1) ▸ (union_mem _ _).mpr ⟨_,(List.drop_sublist _ _).subset hB,xb⟩
  have ek : E∩(W \ (W∩H))=K := by ext x;simp only [K,Finset.mem_inter,Finset.mem_sdiff];have := @sub x;tauto
  change unionSlots (V.drop v) ∩ (W \ (W∩H)) = K at ek
  change IsFullSchedule p m W S at feas
  have srev : S.reverse=s := by simp [S,s]
  have fs : IsFullSchedule rev m W s := srev ▸ reverse_full feas
  have ds : unionSlots s=W := fs.2.2.1
  have dV : unionSlots V=W := full.2.2.1
  have dU : unionSlots U=E := hU.2.2.1
  have vp := sep.2.1;have vl := sep.2.2.1
  have cl : cut.length=v := by simp [cut,vl]
  have total : V.length=v+U.length := by simp only [List.length_drop] at len;omega
  have lengthS : s.length=V.length := by simp [s,cl,total,Nat.add_comm]
  have span {x} (wx : x∈W) : 1 ≤ localTime s x ∧ localTime s x ≤ V.length := by
    obtain ⟨i,hi,xi⟩ := location (ds ▸ wx);rw [slot_time fs.2.1 hi xi];omega
  have inside {x} (hx : x∈E) : localTime s x=localTime U x := by
    obtain ⟨i,hi,xi⟩ := location (dU ▸ hx)
    have is' : i<s.length := by rw [lengthS];omega
    have keep : x∈s[i] := by simpa only [s,List.getElem_append_left hi] using xi
    rw [slot_time fs.2.1 is' keep,slot_time hU.2.1 hi xi]
  have before {x} (wx : x∈W) (ne : x∉E) : localTime V x ≤ v ∧ localTime s x + localTime V x=V.length+1 := by
    obtain ⟨i,hi,xi⟩ := location (dV ▸ wx)
    have iv : i<v := by
      by_contra! h
      have j : i-v < (V.drop v).length := by simp;omega
      exact ne ((union_mem _ _).mpr ⟨_,List.getElem_mem j,by simpa only [List.getElem_drop,show v+(i-v)=i by omega] using xi⟩)
    have il : i<cut.length := by omega
    have js : i<S.length := by simp [S];omega
    have hx : x∈S[i] := by simpa only [S,List.getElem_append_left il,cut,List.getElem_take] using xi
    have htime : localTime S x=i+1 := slot_time feas.2.1 js hx
    have eq := reversed_time feas.2.1 (x := x) ((show unionSlots S=W from feas.2.2.1) ▸ wx)
    rw [srev,htime] at eq
    have sl : S.length=V.length := by simp [S,cl,total]
    rw [slot_time full.2.1 hi xi];omega
  have suffix {x} (hx : x∈E) : v < localTime V x ∧ localTime s x ≤ U.length := by
    obtain ⟨B,hB,xb⟩ := (union_mem _ _).mp hx;obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hB
    have j : v+i < V.length := by simp only [List.length_drop] at hi;omega
    have tm := slot_time full.2.1 j (x := x) (by simpa only [List.getElem_drop] using xb)
    obtain ⟨u,ul,xu⟩ := location (dU ▸ hx);rw [inside hx,slot_time hU.2.1 ul xu,tm];omega
  have keptBounds {z} (hz : z ∈ kept) : 0<z ∧ z ≤ v := by
    have m := (List.pairwise_cons.mp sorted).1 z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    have e : (0::kept)[(0::kept).length-1]=v := by simpa [List.getLast?_eq_getElem?] using last
    have j : i+1 < (0::kept).length := by simp [hi]
    change 0 < kept[i] ∧ (0::kept)[i+1] ≤ v
    refine ⟨m,?_⟩;rw [← e];by_cases h : i+1=(0::kept).length-1
    · simp [h]
    · exact (List.pairwise_iff_getElem.mp sorted _ _ j (by simp) (by omega)).le
  have reflectBounds {z} (hz : z ∈ kept) : U.length<r z ∧ r z ≤ s.length := by have := keptBounds hz;dsimp [r];omega
  have order' : marks.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr;refine ⟨(List.pairwise_cons.mp order).2,List.pairwise_map.mpr (List.pairwise_reverse.mpr ?_),?_⟩
    · apply List.pairwise_iff_getElem.mpr;intro i j il jl lt
      have ab := List.pairwise_iff_getElem.mp (List.pairwise_cons.mp sorted).2 _ _ il jl lt
      have := keptBounds (List.getElem_mem jl);dsimp [r];omega
    · intro x hx y hy;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy;exact (localMarks x hx).2.1.trans_lt (reflectBounds (List.mem_reverse.mp hz)).1
  have inc : ∀ x∈W, ∀ y∈W, rev x y → localTime s x < localTime s y := fun _ hx _ hy h => schedule_inc fs hx hy h
  have ix : v-1<V.length := by omega
  let Z := V.getD (v-1) ∅
  have atC {x} (hx : x∈Z) : x∈W ∧ localTime s x=r v := by
    have xi : x∈V[v-1] := by simpa [Z,List.getD_eq_getElem?_getD,ix] using hx
    have wx : x∈W := dV ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem ix,xi⟩
    have et : localTime V x=v := (slot_time full.2.1 ix xi).trans (Nat.sub_add_cancel vp)
    have ne : x∉E := fun ex => (suffix ex).1.ne' et
    have := (before wx ne).2;refine ⟨wx,?_⟩;dsimp [r];omega
  have sameCut {z} (hz : z∈kept) : slotsBetween s 0 (r z)=slotsBetween V.reverse 0 (r z) := by
    have rd : V.reverse.Pairwise Disjoint := List.pairwise_reverse.mpr (full.2.1.imp fun h => h.symm)
    have dom : unionSlots V.reverse=W := by ext x;simp only [← dV,union_mem,List.mem_reverse]
    ext x;rw [prefix_time fs.2.1,prefix_time rd,ds,dom];apply and_congr_right;intro wx
    have revTime := reversed_time full.2.1 (x := x) (dV ▸ wx); have zb := keptBounds hz
    by_cases ex : x∈E
    · have bd := suffix ex;dsimp [r];omega
    · have bd := before wx ex;omega
  refine ⟨U,ms,ep,hU,by simpa using len,?_,order,ending,?_,?_,fs,?_,order',?_,?_,?_,?_,?_⟩
  · simpa only [ek] using priority
  · simpa only [ek] using ex
  · simpa only [ek] using edges
  · intro e;change marks=[] at e;have mem : r v ∈ marks := List.mem_append_right _ (List.mem_map.mpr ⟨v,List.mem_reverse.mpr vm,rfl⟩);rw [e] at mem;contradiction
  · intro z hz;change 1 ≤ z ∧ z ≤ s.length;change z∈marks at hz;rcases List.mem_append.mp hz with new|old
    · have bd := localMarks z new;exact ⟨bd.1,by omega⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp old;have := reflectBounds (List.mem_reverse.mp hw);omega
  · intro z hz;exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨z,List.mem_reverse.mpr hz,rfl⟩),sameCut hz⟩
  · intro j hj;obtain ⟨jl,ju,k,hk,low⟩ := localMarks j hj
    have inE {x} (wx : x∈W) (h : localTime s x<r v) : x∈E := by by_contra no;have := before wx no;dsimp [r] at h;omega
    let lowSet := K.filter fun x => rr x≤k
    have rep {x} (hx : x∈E) : x∈lowSet ↔ x∈(Finset.univ \ H) ∩ (Finset.univ.filter fun y => rr y ≤ k) := by simp [lowSet,K,hx]
    rw [show unionSlots (V.drop v) ∩ (W \ (W∩H)) = K from ek] at low
    refine ⟨jl,ju,k,hk,low,?_,?_⟩
    · intro x wx lt no;change localTime s x < j at lt;have he := inE wx (show localTime s x<r v by dsimp [r];omega)
      exact low.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨dU ▸ he,mt (rep he).mp no⟩) (inside he ▸ lt)
    · intro x wx lt upper yes;have he := inE wx upper
      exact low.2.2.2.2 x ((rep he).mpr yes) (inside he ▸ lt)
  · intro x wx atV notH
    change r v ≤ localTime s x at atV
    have noE : x∉E := by intro e;have := (suffix e).2;dsimp [r] at atV;omega
    obtain ⟨le,tm⟩ := before wx noE
    rcases le.lt_or_eq with lt|eq
    · exact Finset.mem_union_left _ (sep.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨dV ▸ wx,fun h => notH (Finset.mem_inter.mp h).2⟩) lt)
    · obtain ⟨i,hi,xi⟩ := location (dV ▸ wx);have tt := slot_time full.2.1 hi xi;have ie : i=v-1 := by omega
      exact Finset.mem_union_right _ (by simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix,Option.getD_some,ie] using xi)
  · intro x h wx;change r v ≤ localTime s x;rcases Finset.mem_union.mp h with sx|cx
    · obtain ⟨y,hy,hp'⟩ := (Finset.mem_filter.mp sx).2;exact (atC hy).2 ▸ (inc _ (atC hy).1 _ wx hp').le
    · exact ((atC cx).2).ge
