-- Prove2me | solution 1 for FixedMachinePrec.second_switch_history_predicate
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T09:22:15.069887+00:00
-- url     : https://prove2.me/submissions/c06d0d45-f5d0-49f1-97f7-60b842e57d46

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_a0.hex_58.Thm_FixedMachinePrec_replace_middle_block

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


private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩


private theorem schedule_inc {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) {x y} (hx : x ∈ W) (hy : y ∈ W) (h : p x y) : localTime S x < localTime S y := by
  have dom : unionSlots S=W := hs.2.2.1
  obtain ⟨i,hi,xi⟩ := location (dom ▸ hx);obtain ⟨j,hj,yj⟩ := location (dom ▸ hy)
  rw [slot_time hs.2.1 hi xi,slot_time hs.2.1 hj yj];exact Nat.succ_lt_succ (hs.2.2.2 _ _ hi hj _ _ xi yj h)


set_option maxHeartbeats 2000000 in
theorem solution {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (seed : Finset (Fin N)) (Z : Finset (Fin N)) (outside norm : List (Finset (Fin N)))
    (full : IsFullSchedule p m Finset.univ (norm++Z::outside)) (localS : IsFullSchedule p m seed norm)
    (v : ℕ) (centerSep : Separates p norm (seed∩predCone p Z) v) :
    let B := norm.getD (v-1) ∅
    let E := unionSlots (norm.drop v)
    let K := E \ predCone p Z
    let rev := fun x y => p y x
    let rr := fun x => N+1-rank x
    ∀ (U : List (Finset (Fin N))), IsFullSchedule rev m E U → U.length=norm.length-v →
    let s := norm.take v ++ U.reverse
    IsFullSchedule p m seed s →
    ∀ a b k, a<b → b≤U.length+1 → k≤N → (b=U.length+1 → k=N) →
    let low := K.filter fun x => rr x≤k
    (b<U.length+1 → Separates rev U low b) →
    let X := slotsBetween U a b
    let C := if b=U.length+1 then B else U.getD (b-1) ∅
    let G := (((Finset.univ \ weakPredCone p C) \ weakPredCone p B) \ predCone p Z) ∩ Atom.rankSuffixSet rank (N+1-k)
    (X \ succCone p C ⊆ G) ∧
    (∀ x∈G, norm.length+1-b < localTime (s++Z::outside) x) ∧
    (∀ x∈G, ∀ y, p x y → y∈G) ∧
    (∀ j, 1 ≤ j → j ≤ N+1 → G ∩ Atom.rankSuffixSet rank j ∈ family p rank m 4) := by
  classical
  let B := norm.getD (v-1) ∅
  let E := unionSlots (norm.drop v)
  let K := E \ predCone p Z
  let rev := fun x y => p y x
  let rr := fun x => N+1-rank x
  dsimp only;intro U uf ul fs a b k ab bu kb terminal localSep
  let low := K.filter fun x => rr x ≤ k
  let X := slotsBetween U a b
  let C := if b=U.length+1 then B else U.getD (b-1) ∅
  let s := norm.take v ++ U.reverse
  let G := (((Finset.univ \ weakPredCone p C) \ weakPredCone p B) \ predCone p Z) ∩ Atom.rankSuffixSet rank (N+1-k)
  let time := localTime (s++Z::outside)
  change IsFullSchedule p m seed s at fs
  have vv := centerSep.2.1;have vl := centerSep.2.2.1
  have ds : unionSlots s=seed := fs.2.2.1
  have dn : unionSlots norm=seed := localS.2.2.1
  have du : unionSlots U=E := uf.2.2.1
  have comp : IsFullSchedule p m Finset.univ (s++Z::outside) := by simpa only [List.nil_append] using replace_middle_block m p Finset.univ seed [] norm (Z::outside) s (by simpa only [List.nil_append] using full) dn fs
  have n : norm.length=v+U.length := by change U.length=norm.length-v at ul;omega
  have plen : (norm.take v).length=v := by simp [vl]
  have sl : s.length=norm.length := by simp [s,plen,n]
  have castPrefix (i) (hi : i<s.length) (x : Fin N) (hx : x∈s[i]) : time x=i+1 := by
    have il : i<(s++Z::outside).length := by simp;omega
    apply slot_time comp.2.1 il;simpa only [List.getElem_append_left hi] using hx
  have oldcut {x} (hx : x∈seed) (no : x∉E) : time x=localTime norm x ∧ time x ≤ v := by
    obtain ⟨i,hi,xi⟩ := location (dn ▸ hx)
    have lt : i<v := by
      by_contra! l
      have j : i-v < (norm.drop v).length := by simp;omega
      exact no ((union_mem _ _).mpr ⟨_,List.getElem_mem j,by simpa only [List.getElem_drop,show v+(i-v)=i by omega] using xi⟩)
    have il : i<s.length := by omega
    have e := castPrefix i il x (by simpa only [s,List.getElem_append_left (show i<(norm.take v).length by omega),List.getElem_take] using xi)
    rw [e,slot_time localS.2.1 hi xi];omega
  have side {x} (ex : x∈E) : time x + localTime U x=norm.length+1 := by
    obtain ⟨i,hi,xi⟩ := location (du ▸ ex)
    let j := U.length-1-i
    have jr : j<U.reverse.length := by simp [j];omega
    have mem : x ∈ U.reverse[j] := by simpa only [List.getElem_reverse,show U.length-1-j=i by dsimp [j];omega] using xi
    have js : (norm.take v).length+j<s.length := by rw [sl,plen];dsimp [j];omega
    have e := castPrefix _ js x (by simpa only [s,List.getElem_append_right (by omega : (norm.take v).length ≤ (norm.take v).length+j),Nat.add_sub_cancel_left] using mem)
    rw [e,slot_time uf.2.1 hi xi,plen];dsimp [j];omega
  have inc {x y} (hxy : p x y) : time x < time y := schedule_inc comp (Finset.mem_univ _) (Finset.mem_univ _) hxy
  have vc : v-1<norm.length := by omega
  have bt {x} (bx : x∈B) : time x=v := by
    have ix : v-1<s.length := by omega
    have mem : x∈norm[v-1] := by simpa [B,List.getD_eq_getElem?_getD,vc] using bx
    have e := castPrefix _ ix x (by simpa only [s,List.getElem_append_left (show v-1<(norm.take v).length by omega),List.getElem_take] using mem)
    omega
  have rowTime {q x} (lo : 1≤q) (ub : q ≤ U.length) (hx : x ∈ U.getD (q-1) ∅) : time x=norm.length+1-q := by
    have il : q-1<U.length := by omega
    have u : x∈U[q-1] := by simpa [List.getD_eq_getElem?_getD,il] using hx
    have h := side (du ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem il,u⟩); have := slot_time uf.2.1 il u;omega
  have ct {x} (hx : x∈C) : time x=norm.length+1-b := by
    by_cases e : b=U.length+1
    · have := bt (show x∈B by simpa only [C,if_pos e] using hx);omega
    · exact rowTime (by omega) (by omega) (show x∈U.getD (b-1) ∅ by simpa only [C,if_neg e] using hx)
  have wtime {x} (hx : x∈weakPredCone p C) : time x ≤ norm.length+1-b := by
    rcases Finset.mem_union.mp hx with h|z
    · obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp h).2;exact ct hy ▸ (inc hxy).le
    · exact (ct z).le
  have wcenter {x} (hx : x∈weakPredCone p B) : time x ≤ v := by
    rcases Finset.mem_union.mp hx with h|z
    · obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp h).2;exact bt hy ▸ (inc hxy).le
    · exact (bt z).le
  have keq : ∀ x∈E, x∈low ↔ x∉predCone p Z ∧ N+1-k ≤ rank x := by
    intro x ex; simp only [low,K,Finset.mem_filter,Finset.mem_sdiff,ex,true_and,rr];apply and_congr_right;intro _;have := hr.1 x;omega
  have incE {x} (hx : x∈E) : x∈seed := by obtain ⟨F,hF,hx'⟩ := (union_mem _ _).mp hx;exact dn ▸ (union_mem _ _).mpr ⟨F,(List.drop_sublist _ _).subset hF,hx'⟩
  have beforeCenter {x} (ex : x∈E) : v < localTime norm x := by
    obtain ⟨F,hF,hx⟩ := (union_mem _ _).mp ex;obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hF
    have il : v+i<norm.length := by simp only [List.length_drop] at hi;omega
    have e := slot_time localS.2.1 il (x := x) (by simpa only [List.getElem_drop] using hx);omega
  have beforeInSeed {x} (h : time x ≤ norm.length) : x ∈ seed := by
    have dom : unionSlots (s++Z::outside)=Finset.univ := comp.2.2.1
    obtain ⟨i,hi,xi⟩ := location (s := s++Z::outside) (x := x) (by rw [dom];simp)
    have e : time x=i+1 := slot_time comp.2.1 hi xi;have il : i<s.length := by omega
    exact ds ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem il,by simpa only [List.getElem_append_left il] using xi⟩
  have charG (x) : x∈G ↔ (x∉weakPredCone p C ∧ x∉weakPredCone p B ∧ x∉predCone p Z ∧ N+1-k ≤ rank x) := by simp [G,Atom.rankSuffixSet];tauto
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx; obtain ⟨ax,no⟩ := Finset.mem_sdiff.mp hx
    change x∈X at ax; rw [show X=slotsBetween U a b from rfl,between_mem uf.2.1,du] at ax
    obtain ⟨ex,_,tb⟩ := ax
    have l : x∈low := by
      by_contra notLow
      apply no;by_cases e : b=U.length+1
      · have kn := terminal e;have nx : x∈predCone p Z := by by_contra bad;apply notLow;apply (keq _ ex).mpr;have := hr.1 x;exact ⟨bad,by omega⟩
        have h := centerSep.2.2.2.2 x (Finset.mem_inter.mpr ⟨incE ex,nx⟩) (beforeCenter ex);simpa [C,e,B] using h
      · have h := (localSep (lt_of_le_of_ne bu e)).2.2.2.1 x (Finset.mem_sdiff.mpr ⟨du ▸ ex,notLow⟩) tb
        simpa only [C,if_neg e,predCone,succCone,rev] using h
    have tm := side ex
    apply (charG _).mpr; exact ⟨fun h => by have := wtime h;omega,fun h => by have := wcenter h;omega,(keq _ ex).mp l⟩
  · intro x hx;change norm.length+1-b < time x
    obtain ⟨nc,nb,nz,hrank⟩ := (charG _).mp hx
    by_contra! le
    have sx := beforeInSeed (show time x ≤ norm.length by omega)
    by_cases ex : x∈E
    · have tm := side ex;have lowx := (keq _ ex).mpr ⟨nz,hrank⟩; have locx := location (s := U) (du ▸ ex);obtain ⟨i,hi,xi⟩ := locx
      have it := slot_time uf.2.1 hi xi
      have bactual : b ≤ U.length := by omega
      have notEnd : b≠U.length+1 := by omega
      apply nc;rcases (show b ≤ localTime U x by omega).eq_or_lt with e|l
      · apply Finset.mem_union_right;have eq : b-1=i := by omega
        simpa only [C,if_neg notEnd,List.getD_eq_getElem?_getD,eq,List.getElem?_eq_getElem hi,Option.getD_some] using xi
      · have h := (localSep (by omega)).2.2.2.2 x lowx l;exact Finset.mem_union_left _ (by simpa only [C,if_neg notEnd,predCone,succCone,rev] using h)
    · obtain ⟨t,le'⟩ := oldcut sx ex;apply nb
      rcases le'.lt_or_eq with lt|e
      · exact Finset.mem_union_left _ (centerSep.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨dn ▸ sx,fun h => nz (Finset.mem_inter.mp h).2⟩) (t ▸ lt))
      · obtain ⟨i,il,xi⟩ := location (s := norm) (dn ▸ sx); have it := slot_time localS.2.1 il xi;have eq : v-1=i := by omega
        exact Finset.mem_union_right _ (by simpa only [B,List.getD_eq_getElem?_getD,eq,List.getElem?_eq_getElem il,Option.getD_some] using xi)
  · intro x hx y xy;obtain ⟨nc,nb,nz,h⟩ := (charG _).mp hx
    have down {A : Finset (Fin N)} (h : y∈weakPredCone p A) : x∈weakPredCone p A := by
      rcases Finset.mem_union.mp h with h|a
      · obtain ⟨z,hz,yz⟩ := (Finset.mem_filter.mp h).2;exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,hp.2 _ _ _ xy yz⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,a,xy⟩)
    have nzy : y∉predCone p Z := by rintro hy;obtain ⟨z,hz,yz⟩ := (Finset.mem_filter.mp hy).2; exact nz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,hp.2 _ _ _ xy yz⟩)
    exact (charG _).mpr ⟨fun hy => nc (down hy),fun hy => nb (down hy),nzy,h.trans (hr.2.2 _ _ xy).le⟩
  · intro j pos bound
    have zsz : Z.card=m := (full.1 _ (List.mem_append_right _ List.mem_cons_self)).1
    have bsz : B.card=m := by simpa [B,List.getD_eq_getElem?_getD,vc] using (localS.1 _ (List.getElem_mem vc)).1
    have csz : C.card=m := by
      by_cases e : b=U.length+1
      · simpa only [C,if_pos e] using bsz
      · have il : b-1<U.length := by omega
        simpa only [C,if_neg e,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem il,Option.getD_some] using (uf.1 _ (List.getElem_mem il)).1
    let t := max j (N+1-k)
    let f : Formula N := .inter (.inter (.inter (.compl (.atom (.weakPred C))) (.compl (.atom (.weakPred B)))) (.compl (.atom (.pred Z)))) (.atom (.rankSuffix t))
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,f,⟨⟨⟨csz,bsz⟩,zsz⟩,⟨by dsimp [t];omega,by dsimp [t];omega⟩⟩,le_rfl,?_⟩
    ext x;simp only [f,Formula.eval,Atom.eval,G,t,Atom.rankSuffixSet,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,max_le_iff];tauto
