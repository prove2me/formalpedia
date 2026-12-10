-- Prove2me | solution 1 for DynApproxIdx.Main.absolute_compact_majority_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:35:37.930184+00:00
-- url     : https://prove2.me/submissions/a05eeaa3-fb7a-4c4d-a65c-b9a631b5101d

import Definitions.hex_83.hex_68.Def_DynApproxIdx_Main_AbsoluteMajorityWindow
import Theorems.hex_94.hex_6b.Thm_DynApproxIdx_Main_ordered_terminal_prefix_range

open DynApproxIdx.Main DynApproxIdx.Main.AbsoluteMajorityWindow DynApproxIdx.Main.CompactMajorityReference
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.TerminalPrefixSearch
set_option maxHeartbeats 1500000

private theorem lcpAppend (p x y : Word) : lcp (p++x) (p++y)=p.length+lcp x y := by
  induction p with
  | nil => simp
  | cons a p ih => simp [lcp,ih];omega

private theorem stripAppend (p x y : Word) : GreedyPrefix.strip (p++x) (p++y)=GreedyPrefix.strip x y := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa [GreedyPrefix.strip] using ih

private theorem keyAppend (p x y : Word) : keyCmp (p++x) (p++y)=keyCmp x y := by
  simp [keyCmp,stripAppend]

private theorem joinDrop (keys : Array Word) (v : Window) (p : Word) (len : p.length=v.offset)
    (prefixes : ∀ i,v.lo ≤ i → i < v.hi → p <+: raw keys i) (j : ℕ) (inView : j < amount v) :
    raw keys (v.lo+j)=p++atKey keys v j := by
  have before := prefixes (v.lo+j) (by omega) (by have := inView;change _ < v.hi-v.lo at this;omega)
  have := List.prefix_iff_eq_append.mp before
  simpa only [raw,atKey,len] using this.symm

private theorem sharedAbs (keys : Array Word) (v : Window) (ok : Valid keys v) :
    v.offset ≤ common keys v ∧ common keys v=v.offset+shared keys v := by
  obtain ⟨lo,hi,p,len,holds⟩:=ok
  have nz : 0 < amount v := by unfold amount;omega
  have last : v.lo+(amount v-1)=v.hi-1 := by unfold amount;omega
  have l:=joinDrop keys v p len holds 0 nz
  have r:=joinDrop keys v p len holds (amount v-1) (by omega)
  rw [Nat.add_zero] at l
  rw [last] at r
  have eq : common keys v=v.offset+shared keys v := by
    unfold common shared
    rw [l,r,lcpAppend,len]
  exact ⟨by omega,eq⟩

private theorem seekShift (fuel base low width : ℕ) (abs rel : ℕ→Bool)
    (together : ∀ i,low ≤ i → i < low+width → abs (base+i)=rel i) :
    seek fuel (base+low) width abs =
      let r:=seek fuel low width rel
      (base+r.1,r.2.map (base+·)) := by
  induction fuel generalizing low width with
  | zero => rfl
  | succ f ih =>
    cases width with
    | zero => rfl
    | succ w =>
      let half:=(w+1)/2
      let i:=low+half
      have hit : abs ((base+low)+half)=rel i := by
        rw [Nat.add_assoc]
        exact together i (by dsimp [i];omega) (by dsimp [i,half];omega)
      let aa:=if abs ((base+low)+half) then seek f (base+low) half abs else seek f ((base+low)+half+1) (w-half) abs
      let rr:=if rel i then seek f low half rel else seek f (i+1) (w-half) rel
      change (aa.1,((base+low)+half)::aa.2)=(base+rr.1,(base+i)::rr.2.map (base+·))
      dsimp only [aa,rr]
      rw [hit]
      by_cases works : rel i=true
      · have recur:=ih low half (fun j a b=>together j a (by dsimp [half] at b;omega))
        rw [if_pos works,if_pos works,recur]
        simp [i,Nat.add_assoc]
      · have recur:=ih (i+1) (w-half) (fun j a b=>together j (by dsimp [i] at a;omega) (by dsimp [i,half] at a b;omega))
        rw [if_neg works,if_neg works,show (base+low)+half+1=base+(i+1) by simp [i,Nat.add_assoc],recur]
        simp [i,Nat.add_assoc]

private theorem liftSearch (keys : Array Word) (v : Window) (p part : Word) (len : p.length=v.offset)
    (prefixes : ∀ i,v.lo ≤ i → i < v.hi → p <+: raw keys i) (strict : Bool) :
    search keys v strict (p++part) =
      let r:=bounds keys v part strict
      (v.lo+r.1,r.2.map (v.lo+·)) := by
  unfold search bounds
  refine seekShift _ v.lo 0 (amount v) _ _ ?_
  intro i lo hi
  rw [Nat.zero_add] at hi
  unfold prefixTest CompactMajorityReference.probe
  rw [if_pos hi,joinDrop keys v p len prefixes i hi,keyAppend] <;> rfl

private theorem appendCancel (p x y : Word) (h : p++x≤p++y) : x≤y := by
  induction p with
  | nil => exact h
  | cons c p ih =>
    apply ih
    rcases lt_or_eq_of_le h with lt | eq
    · apply le_of_lt
      simpa [List.cons_lt_cons_iff] using lt
    · exact le_of_eq (List.cons.inj eq).2

private theorem lcpInfo (a b : Word) :
    let d:=lcp a b
    d ≤ a.length ∧ d ≤ b.length ∧ a.take d=b.take d ∧
      (d < a.length → d < b.length → a.take (d+1)≠b.take (d+1)) := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [lcp]
    | cons y b =>
      by_cases h : x=y
      · subst y
        simpa [lcp,Nat.add_comm 1] using ih b
      · simp [lcp,h]

private theorem boundsRun (keys : Array Word) (v : Window) (p : Word) (s : Bool) :
    bounds keys v p s=TerminalPrefixSearch.run s p (words keys v) := by
  have cmp : CompactMajorityReference.probe keys v s p=TerminalPrefixSearch.test s p (words keys v) := by
    funext j
    by_cases h : j < amount v <;> simp [CompactMajorityReference.probe,TerminalPrefixSearch.test,words,List.getElem?_ofFn,h] <;> first | (cases keyCmp p (atKey keys v j) <;> rfl) | (cases keyCmp p [] <;> rfl)
  simp [bounds,TerminalPrefixSearch.run,cmp,words]

private theorem relativeSorted (keys : Array Word) (v : Window) (ordered : sorted keys) (ok : Valid keys v) :
    ∀ i j,i < amount v → j < amount v → i ≤ j → atKey keys v i ≤ atKey keys v j := by
  obtain ⟨range,ceiling,p,len,all⟩:=ok
  intro i j hi hj order
  have prior := ordered (v.lo+i) (v.lo+j) (by omega) (by change j < v.hi-v.lo at hj;omega)
  rw [joinDrop keys v p len all i hi,joinDrop keys v p len all j hj] at prior
  exact appendCancel p _ _ prior

private theorem exactRange (keys : Array Word) (v : Window) (p : Word)
    (ordered : ∀ i j, i < amount v → j < amount v → i ≤ j → atKey keys v i ≤ atKey keys v j) :
    let a := bounds keys v p false
    let b := bounds keys v p true
    a.1 ≤ b.1 ∧ b.1 ≤ amount v ∧
      ∀ i,i < amount v → ((a.1 ≤ i ∧ i < b.1) ↔ p <+: atKey keys v i) := by
  have ⟨le,fit,ex,_,_⟩:=ordered_terminal_prefix_range p (words keys v) (by
    intro i j hi hj ij
    simpa [words] using ordered i j (by simpa [words] using hi) (by simpa [words] using hj) ij)
  rw [boundsRun,boundsRun]
  exact ⟨le,by simpa [words] using fit,fun i hi=>by simpa [words] using ex i (by simpa [words] using hi)⟩

theorem solution : AbsoluteMajorityWindow.Spec := by
  refine ⟨sharedAbs,?_⟩
  intro keys v ordered valid
  obtain ⟨v0,vn,p,plen,all⟩:=valid
  have nz : 0 < amount v := by unfold amount;omega
  have viewSorted:=relativeSorted keys v ordered ⟨v0,vn,p,plen,all⟩
  obtain ⟨_,cup⟩:=sharedAbs keys v ⟨v0,vn,p,plen,all⟩
  let d:=shared keys v
  let med:=atKey keys v (amount v/2)
  let stem:=med.take (d+1)
  have cut : common keys v=v.offset+d := cup
  have medianEq : raw keys (median v)=p++med := joinDrop keys v p plen all _ (by omega)
  have relActive : common keys v < (raw keys (median v)).length ↔ d < med.length := by
    rw [medianEq,List.length_append,plen,cut]
    omega
  by_cases active : d < med.length
  · have full : (raw keys (median v)).take (common keys v+1)=p++stem := by
      rw [medianEq,cut,List.take_append,List.take_of_length_le (by omega : p.length ≤ v.offset+d+1)]
      rw [show v.offset+d+1-p.length=d+1 by omega]
    let low:=(bounds keys v stem false).1
    let high:=(bounds keys v stem true).1
    obtain ⟨order,fit,exactRange⟩:=exactRange keys v stem viewSorted
    change low ≤ high at order
    change high ≤ amount v at fit
    have stemLength:stem.length=d+1 := by simp [stem,Nat.min_eq_left (by omega : d+1 ≤ med.length)]
    have readLo := liftSearch keys v p stem plen all false
    have readHi := liftSearch keys v p stem plen all true
    have strictA : common keys v < (raw keys (median v)).length := relActive.mpr active
    have candidate : AbsoluteMajorityWindow.branch keys v =
        ⟨d,(if amount v < 2*(high-low) then some ⟨v.lo+low,v.lo+high,v.offset+d+1⟩ else none),
          (bounds keys v stem false).2.length+(bounds keys v stem true).2.length⟩ := by
      unfold AbsoluteMajorityWindow.branch
      rw [if_pos strictA,full]
      dsimp only
      rw [readLo,readHi]
      simp only [List.length_map]
      rw [cut,show v.offset+d-v.offset=d by omega,show v.lo+high-(v.lo+low)=high-low by omega]
    have same : CompactMajorityReference.branch keys v =
        ⟨d,(if amount v < 2*(high-low) then some ⟨v.lo+low,v.lo+high,v.offset+d+1⟩ else none),
          (bounds keys v stem false).2.length+(bounds keys v stem true).2.length⟩ := by
      exact if_pos active
    refine ⟨candidate.trans same.symm,?_⟩
    intro w next
    rw [candidate] at next
    by_cases large : amount v < 2*(high-low)
    · have eq : ⟨v.lo+low,v.lo+high,v.offset+d+1⟩=w := Option.some.inj (by simpa only [if_pos large] using next)
      subst w
      have upper : v.lo+high ≤ v.hi := by
        change high ≤ v.hi-v.lo at fit
        omega
      constructor
      · have positive : v.lo+low < v.lo+high := by omega
        refine ⟨positive,upper.trans vn,p++stem,by simp [plen,stemLength,Nat.add_assoc],?_⟩
        intro i lowI highI
        change v.lo+low ≤ i at lowI
        change i < v.lo+high at highI
        have jRange : i-v.lo < amount v := by omega
        have inside : low ≤ i-v.lo ∧ i-v.lo < high := by omega
        have follows := (exactRange (i-v.lo) jRange).mp inside
        have read := joinDrop keys v p plen all (i-v.lo) jRange
        rw [show v.lo+(i-v.lo)=i by omega] at read
        rw [read]
        obtain ⟨tail,rest⟩:=follows
        exact ⟨tail,by rw [List.append_assoc,rest]⟩
      · change v.lo+high-(v.lo+low)<amount v
        by_contra! contra
        have a0:low=0 := by omega
        have bn:high=amount v := by omega
        have allMatched (i : ℕ) (within : i < amount v) : stem <+: atKey keys v i :=
          (exactRange i within).mp (by omega)
        have lhs := allMatched 0 nz
        have rhs := allMatched (amount v-1) (by omega)
        have info := lcpInfo (atKey keys v 0) (atKey keys v (amount v-1))
        have different := info.2.2.2
        change _ → _ → (atKey keys v 0).take (d+1)≠(atKey keys v (amount v-1)).take (d+1) at different
        have e1 := (List.prefix_iff_eq_take.mp lhs).symm
        have e2 := (List.prefix_iff_eq_take.mp rhs).symm
        rw [stemLength] at e1 e2
        have ll := lhs.length_le
        have rr := rhs.length_le
        rw [stemLength] at ll rr
        exact different (by change d < _;omega) (by change d < _;omega) (e1.trans e2.symm)
    · simp [large] at next
  · have remain : ¬ common keys v < (raw keys (median v)).length := fun h=>active (relActive.mp h)
    have abs : AbsoluteMajorityWindow.branch keys v=⟨d,none,0⟩ := by
      unfold AbsoluteMajorityWindow.branch
      rw [if_neg remain,cut,show v.offset+d-v.offset=d by omega]
    have rel : CompactMajorityReference.branch keys v=⟨d,none,0⟩ := if_neg active
    exact ⟨abs.trans rel.symm,fun w next=>by simp [abs] at next⟩
