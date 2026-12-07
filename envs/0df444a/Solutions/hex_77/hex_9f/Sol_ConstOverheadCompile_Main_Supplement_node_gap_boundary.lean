-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.node_gap_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T20:14:31.25186+00:00
-- url     : https://prove2.me/submissions/00ae5640-c536-4e10-90b7-56884fa840f8

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels
set_option maxHeartbeats 2000000

namespace GapTreeProof
def before (xs : List Nat) (a : Nat) := xs.filter (fun x => decide (x < a))
def inside (xs : List Nat) (a b : Nat) := xs.filter (fun x => decide (a   ≤   x ∧ x < b))
def after (xs : List Nat) (b : Nat) := xs.filter (fun x => decide (b   ≤   x))

theorem filter_cut (xs : List Nat) (a : Nat) (hs : xs.Pairwise (· < ·)) :
    xs = before xs a ++ after xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    by_cases h : x < a
    · simp only [before,after,List.filter_cons,decide_eq_true h,if_true,decide_eq_false_iff_not.mpr
        (show ¬ a   ≤   x by omega),if_false,List.cons_append]
      exact congrArg (List.cons x) (ih ht)
    · have hge : a   ≤   x := by omega
      have hz : before xs a = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have := hx y hy
        simp [show ¬ y < a by omega]
      have ha : after xs a = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        have := hx y hy
        simp [show a   ≤   y by omega]
      unfold before at hz
      unfold after at ha
      simp [before,after,h,hge,hz,ha]

theorem cut_four (xs : List Nat) (a b c : Nat) (hab : a   ≤   b) (hbc : b   ≤   c)
    (hs : xs.Pairwise (· < ·)) :
    xs = before xs a ++ inside xs a b ++ inside xs b c ++ after xs c := by
  have h1 := filter_cut xs a hs
  have h2 := filter_cut (after xs a) b (hs.filter _)
  have h3 := filter_cut (after (after xs a) b) c ((hs.filter _).filter _)
  have h4 : before (after xs a) b = inside xs a b := by
    simp only [before,after,inside,List.filter_filter]
    congr 1
    funext x
    simp [Bool.and_comm]
  have h5 : before (after (after xs a) b) c = inside xs b c := by
    simp only [before,after,inside,List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  have h6 : after (after (after xs a) b) c = after xs c := by
    simp only [after,List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [h2,h4,h3,h5,h6] at h1
  simpa [List.append_assoc] using h1

theorem getElem_cut {xs l r : List Nat} (cut : Nat) (he : xs=l++r)
    (hl : ∀ x ∈ l, x < cut) (hr : ∀ x ∈ r, cut  ≤  x)
    (i : Nat) (hi : i < xs.length) : xs[i] < cut ↔ i < l.length := by
  subst xs
  by_cases h : i < l.length
  · rw [List.getElem_append_left h]
    exact iff_of_true (hl _ (List.getElem_mem _)) h
  · have hh : l.length  ≤  i := by omega
    rw [List.getElem_append_right hh]
    have hidx : i-l.length < r.length := by simp at hi; omega
    have hx := hr (r[i-l.length]) (List.getElem_mem hidx)
    exact iff_of_false (by omega) h

theorem get_eq_of_list_eq {xs ys : List Nat} (he : xs=ys) (i : Nat) (h : i < xs.length) :
    xs[i] = ys[i]'(by rw [← he]; exact h) := by
  subst ys
  rfl

def gapList (xs : List Nat) (k : Nat) : List (Nat × Nat) := (xs.zip (xs.drop 1)).take k

theorem mem_gapList {xs : List Nat} {k : Nat} {z : Nat × Nat} :
    z ∈ gapList xs k ↔ ∃ (i : Nat) (hi : i+1 < xs.length), i < k ∧
      z=(xs[i]'(by omega), xs[i+1]) := by
  constructor
  · intro hz
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz
    have hh : i < min k (min xs.length (xs.length-1)) := by
      simpa [gapList,List.length_take,List.length_zip,List.length_drop] using hi
    have hit : i+1 < xs.length := by omega
    refine ⟨i,hit,by omega,?_⟩
    rw [← he]
    simp only [gapList,List.getElem_take,List.getElem_zip,List.getElem_drop]
    simp [Nat.add_comm]
  · rintro ⟨i,hi,hk,rfl⟩
    have h : i < (gapList xs k).length := by
      simp [gapList,List.length_take,List.length_zip,List.length_drop]; omega
    apply List.mem_iff_getElem.mpr
    refine ⟨i,h,?_⟩
    simp only [gapList,List.getElem_take,List.getElem_zip,List.getElem_drop]
    simp [Nat.add_comm]

def gapPred (lo mid hi n : Nat) (z : Nat × Nat) : Bool :=
  decide (lo  ≤  z.1 ∧ z.1 < mid ∧ mid  ≤  z.2 ∧ z.2 < hi ∧ z.2-z.1  ≤  n)

def candidate (xs : List Nat) (lo mid hi k n : Nat) : Nat :=
  let l := inside xs lo mid
  let r := inside xs mid hi
  if (before xs lo).length+l.length  ≤  k then
    match l.getLast?,r.head? with
    | some a,some b => if b-a  ≤  n then b-a else 0
    | _,_ => 0
  else 0

theorem gap_find (xs : List Nat) (lo mid hi k n : Nat)
    (hlo : lo  ≤  mid) (hhi : mid  ≤  hi) (hs : xs.Pairwise (· < ·)) :
    (match (gapList xs k).find? (gapPred lo mid hi n) with
      | none => 0
      | some z => z.2-z.1) = candidate xs lo mid hi k n := by
  classical
  let a := before xs lo
  let l := inside xs lo mid
  let r := inside xs mid hi
  let b := after xs hi
  have he : xs=(a++l)++(r++b) := by
    simpa [a,l,r,b,List.append_assoc] using cut_four xs lo mid hi hlo hhi hs
  have hal : ∀ x ∈ a++l, x < mid := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · have ht := (List.mem_filter.mp hx).2
      have h : x < lo := of_decide_eq_true ht
      omega
    · exact (of_decide_eq_true (List.mem_filter.mp hx).2 : lo  ≤  x ∧ x < mid).2
  have hrb : ∀ x ∈ r++b, mid  ≤  x := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact (of_decide_eq_true (List.mem_filter.mp hx).2 : mid  ≤  x ∧ x < hi).1
    · have h : hi  ≤  x := of_decide_eq_true (List.mem_filter.mp hx).2
      omega
  have ha : ∀ x ∈ a, x < lo := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hb : ∀ x ∈ b, hi  ≤  x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hl : ∀ x ∈ l, lo  ≤  x ∧ x < mid := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hr : ∀ x ∈ r, mid  ≤  x ∧ x < hi := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hlen : xs.length=a.length+l.length+r.length+b.length := by
    have hh := congrArg List.length he
    simp only [List.length_append] at hh
    omega
  -- Any eligible pair must be the unique boundary between l and r.
  have hmatch (z : Nat×Nat) (hz : z∈gapList xs k) (hp : gapPred lo mid hi n z=true) :
      a.length+l.length  ≤  k ∧ l.getLast?=some z.1 ∧ r.head?=some z.2 ∧ z.2-z.1  ≤  n := by
    obtain ⟨i,hii,hik,hz'⟩ := mem_gapList.mp hz
    subst z
    have hpred : lo  ≤  xs[i]'(by omega) ∧ xs[i]'(by omega) < mid ∧ mid  ≤  xs[i+1] ∧ xs[i+1] < hi ∧
      xs[i+1]-xs[i]'(by omega)  ≤  n := of_decide_eq_true hp
    have hi₁ := (getElem_cut mid he hal hrb i (by omega)).mp hpred.2.1
    have hi₂ : ¬i+1 < (a++l).length := by
      intro h; have := (getElem_cut mid he hal hrb (i+1) hii).mpr h
      omega
    simp only [List.length_append] at hi₁ hi₂
    have hirank : i+1=a.length+l.length := by omega
    have hp1 : l≠[] := by
      intro hnil
      have hmem : xs[i]'(by omega) ∈ a := by
        have he' : xs=a++(r++b) := by simpa [hnil] using he
        have hidx : i < a.length := by simp [hnil] at hirank; omega
        have hh : xs[i]'(by omega) = a[i] := by
          rw [get_eq_of_list_eq he' _ _]
          rw [List.getElem_append_left hidx]
        rw [hh]
        exact List.getElem_mem _
      exact (not_lt_of_ge hpred.1) (ha _ hmem)
    have hp2 : r≠[] := by
      intro hnil
      have he' : xs=(a++l)++b := by simpa [hnil] using he
      have hmem : xs[i+1]∈b := by
        have hbidx : i+1-(a++l).length < b.length := by simp [hnil] at hlen; simp [hirank]; omega
        have hh : xs[i+1] = b[i+1-(a++l).length] := by
          rw [get_eq_of_list_eq he' _ _]
          rw [List.getElem_append_right (by simp; omega)]
        rw [hh]
        exact List.getElem_mem _
      exact (not_lt_of_ge (hb _ hmem)) hpred.2.2.2.1
    have hll : 0 < l.length := by by_contra hn; exact hp1 (List.length_eq_zero_iff.mp (by omega))
    have hrr : 0 < r.length := by by_contra hn; exact hp2 (List.length_eq_zero_iff.mp (by omega))
    have hleft : xs[i]'(by omega) = l[l.length-1]'(by omega) := by
      rw [get_eq_of_list_eq he _ _]
      rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by omega)]
      congr 1
      omega
    have hright : xs[i+1] = r[0]'(by omega) := by
      rw [get_eq_of_list_eq he _ _]
      rw [List.getElem_append_right (by simp; omega)]
      have ht : i+1-(a++l).length=0 := by simp; omega
      rw [List.getElem_append_left (by omega)]
      congr 1
    refine ⟨by omega,?_,?_,hpred.2.2.2.2⟩
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),hleft]
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hrr,hright]
  -- Conversely, the eligible boundary pair occurs among the first k gaps.
  have hrev (u v : Nat) (hL : l.getLast?=some u) (hR : r.head?=some v)
      (hk : a.length+l.length  ≤  k) (hn : v-u  ≤  n) :
      (u,v)∈gapList xs k ∧ gapPred lo mid hi n (u,v)=true := by
    have hll : 0 < l.length := by
      by_contra hh
      have hz : l=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hz] at hL
    have hrr : 0 < r.length := by
      by_contra hh
      have hz : r=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hz] at hR
    let i := a.length+l.length-1
    have hii : i+1 < xs.length := by dsimp [i]; omega
    have hik : i < k := by dsimp [i]; omega
    have hleft : xs[i]'(by omega) = l[l.length-1]'(by omega) := by
      rw [get_eq_of_list_eq he _ _]
      rw [List.getElem_append_left (by simp[i]; omega),List.getElem_append_right (by dsimp[i]; omega)]
      congr 1
      dsimp [i]; omega
    have hright : xs[i+1] = r[0]'(by omega) := by
      rw [get_eq_of_list_eq he _ _]
      rw [List.getElem_append_right (by simp[i]; omega)]
      rw [List.getElem_append_left (by simp[i]; omega)]
      congr 1
      simp [i]; omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hL
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hrr,Option.some.injEq] at hR
    have hLu : u∈l := hL ▸ List.getElem_mem _
    have hRv : v∈r := hR ▸ List.getElem_mem _
    refine ⟨mem_gapList.mpr ⟨i,hii,hik,?_⟩,decide_eq_true ⟨(hl _ hLu).1,(hl _ hLu).2,(hr _ hRv).1,(hr _ hRv).2,hn⟩⟩
    rw [hleft,hright,hL,hR]
  cases hf : (gapList xs k).find? (gapPred lo mid hi n) with
  | some z =>
    obtain ⟨hk,hL,hR,hn⟩ := hmatch z (List.mem_of_find?_eq_some hf) (List.find?_some hf)
    unfold candidate
    change z.2-z.1 = (if a.length+l.length  ≤  k then _ else 0)
    rw [if_pos hk]
    change _ = (match l.getLast?,r.head? with | some a,some b => if b-a  ≤  n then b-a else 0 | _,_ => 0)
    rw [hL,hR]
    simp [hn]
  | none =>
    have hall := List.find?_eq_none.mp hf
    unfold candidate
    change 0 = (if a.length+l.length  ≤  k then _ else 0)
    by_cases hk : a.length+l.length  ≤  k
    · rw [if_pos hk]
      cases hL : l.getLast? with
      | none => rfl
      | some u =>
        cases hR : r.head? with
        | none => rfl
        | some v =>
          by_cases hn : v-u  ≤  n
          · obtain ⟨hmem,hp⟩ := hrev u v hL hR hk hn
            exact False.elim (hall _ hmem hp)
          · simp [hn]
    · simp [hk]
end GapTreeProof

open GapTreeProof
namespace GapTreeProof

def leaves {M : Nat} (s : Fin M → Bool) : List Nat :=
  0 :: (List.ofFn fun i : Fin M => if s i then some (i.val+1) else none).filterMap id

theorem leaves_sorted {M : Nat} (s : Fin M → Bool) :
    (leaves s).Pairwise (· < ·) := by
  unfold leaves
  apply List.pairwise_cons.mpr
  constructor
  · intro x hx
    obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ho
    rw [← hi] at he
    by_cases h : s i = true <;> simp [h] at he
    omega
  · let f : Fin M → Option Nat := fun i => if s i then some (i.val+1) else none
    have h : (List.ofFn (id : Fin M → Fin M)).Pairwise (· < ·) :=
      List.pairwise_ofFn.mpr fun _ _ h => h
    have hh := h.filterMap f (S:= (· < ·)) (by
      intro a b hab u hu v hv
      by_cases ha : s a = true <;> by_cases hb : s b = true <;>
        simp [f,ha,hb] at hu hv
      change a.val < b.val at hab
      omega)
    have he : (List.ofFn (fun i : Fin M => if s i then some (i.val+1) else none)).filterMap id =
        (List.ofFn (id : Fin M → Fin M)).filterMap f := by
      have hm : List.ofFn f = (List.ofFn (id : Fin M → Fin M)).map f := by
        simp [List.map_ofFn,Function.comp_def]
      change (List.ofFn f).filterMap id = _
      rw [hm,List.filterMap_map]
      rfl
    rw [he]
    exact hh

theorem leaves_bound {M : Nat} (s : Fin M → Bool) (x : Nat) (hx : x∈leaves s) : x  ≤  M := by
  unfold leaves at hx
  rcases List.mem_cons.mp hx with rfl|hx
  · omega
  · obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ho
    rw [← hi] at he
    by_cases h : s i=true <;> simp [h] at he
    have := i.isLt
    omega

theorem dyadic_pred (S t x y n : Nat) (hS : 0 < S) (hxy : x < y) :
    (x/(2*S)=t ∧ y/(2*S)=t ∧ x/S≠y/S ∧ y-x  ≤  n) ↔
      (t*(2*S)  ≤  x ∧ x < t*(2*S)+S ∧ t*(2*S)+S  ≤  y ∧ y < (t+1)*(2*S) ∧ y-x  ≤  n) := by
  have h2 : 0 < 2*S := by omega
  have hlow : t*(2*S)=(2*t)*S := by simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  -- Division by S has exactly two possible values in the parent interval.
  have hclass (z : Nat) (hz : z/(2*S)=t) : z/S=2*t ∨ z/S=2*t+1 := by
    have hp := (Nat.div_eq_iff h2).mp hz
    have hmul : t*(2*S)=(2*t)*S := by
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    have hbeg : 2*t  ≤  z/S := (Nat.le_div_iff_mul_le hS).mpr (by rw [←hmul]; exact hp.1)
    have hend : z/S < 2*t+2 := (Nat.div_lt_iff_lt_mul hS).mpr (by
      rw [Nat.add_mul,←hmul]; omega)
    omega
  constructor
  · rintro ⟨hx,hy,hne,hn⟩
    have hxy' := Nat.div_le_div_right (c:=S) hxy.le
    have hx2 := hclass x hx
    have hy2 := hclass y hy
    have hhx : x/S=2*t := by omega
    have hhy : y/S=2*t+1 := by omega
    have hx' := (Nat.div_eq_iff hS).mp hhx
    have hy' := (Nat.div_eq_iff hS).mp hhy
    rw [Nat.add_mul,Nat.one_mul] at hy'
    rw [hlow]
    rw [Nat.add_mul,Nat.one_mul,hlow]
    omega
  · rintro ⟨hlo,hmid,hmiy,hhi,hn⟩
    have hx : x/(2*S)=t := (Nat.div_eq_iff h2).mpr ⟨hlo,by omega⟩
    have hy : y/(2*S)=t := (Nat.div_eq_iff h2).mpr ⟨by omega,by rw [Nat.add_mul,Nat.one_mul] at hhi; omega⟩
    have hx' : x/S=2*t := (Nat.div_eq_iff hS).mpr (by rw [←hlow]; omega)
    have hy' : y/S=2*t+1 := (Nat.div_eq_iff hS).mpr (by
      rw [Nat.add_mul,Nat.one_mul,←hlow]
      rw [Nat.add_mul,Nat.one_mul] at hhi
      omega)
    exact ⟨hx,hy,by omega,hn⟩

def originalPred (h t n : Nat) (z : Nat×Nat) : Bool :=
  decide (0 < h ∧ z.1/2^h=t ∧ z.2/2^h=t ∧ z.1/2^(h-1) ≠ z.2/2^(h-1) ∧ z.2-z.1  ≤  n)

theorem find_congr {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x∈xs, p x=q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    simp only [List.find?_cons,ha,ih (fun x hx => h x (by simp [hx]))]

theorem node_semantics {M : Nat} (s : Fin M → Bool) (h t k n : Nat) (hh : 0 < h) :
    (match (gapList (leaves s) k).find? (originalPred h t n) with
      | none => 0
      | some z => z.2-z.1) =
     candidate (leaves s) (t*2^h) (t*2^h+2^(h-1)) ((t+1)*2^h) k n := by
  have hs := leaves_sorted s
  have hpow : 2^h=2*2^(h-1) := by
    conv_lhs => rw [show h=(h-1)+1 by omega,pow_succ]
    rw [Nat.mul_comm]
  have hf : (gapList (leaves s) k).find? (originalPred h t n) =
      (gapList (leaves s) k).find? (gapPred (t*2^h) (t*2^h+2^(h-1)) ((t+1)*2^h) n) := by
    apply find_congr
    intro z hz
    obtain ⟨i,hi,_,rfl⟩ := mem_gapList.mp hz
    have hxy := List.pairwise_iff_getElem.mp hs i (i+1) (by omega) hi (by omega)
    apply Bool.eq_iff_iff.mpr
    simp only [originalPred,gapPred,decide_eq_true_eq,hh,true_and]
    rw [hpow]
    exact dyadic_pred _ _ _ _ _ (Nat.pow_pos (by decide)) hxy
  rw [hf]
  apply gap_find _ _ _ _ _ _ (by omega) _ hs
  rw [Nat.add_mul,Nat.one_mul,hpow]
  omega
end GapTreeProof

theorem solution {M : ℕ} (s : Qubits M) (h t k n : ℕ) (hh : 0 < h) :
    let lo := t * 2^h
    let mid := lo + 2^(h-1)
    let hi := (t+1)*2^h
    let L := (oneLeaves s).filter (fun x => decide (lo   ≤   x ∧ x < mid))
    let R := (oneLeaves s).filter (fun x => decide (mid   ≤   x ∧ x < hi))
    let p := ((oneLeaves s).filter (fun x => decide (x < lo))).length
    nodeGap s k n h t =
      if p+L.length   ≤   k then
        match L.getLast?, R.head? with
        | some a, some b => if b-a   ≤   n then b-a else 0
        | _, _ => 0
      else 0 := by
  have he : nodeGap s k n h t =
      (match (GapTreeProof.gapList (GapTreeProof.leaves s) k).find? (GapTreeProof.originalPred h t n) with
      | none => 0 | some z => z.2-z.1) := by
    unfold nodeGap
    change (match (GapTreeProof.gapList (GapTreeProof.leaves s) k).find? (GapTreeProof.originalPred h t n) with
      | none => 0 | some (a,b) => b-a) = _
    cases (GapTreeProof.gapList (GapTreeProof.leaves s) k).find? (GapTreeProof.originalPred h t n) with
    | none => rfl
    | some p => cases p; rfl
  rw [he]
  exact GapTreeProof.node_semantics s h t k n hh
