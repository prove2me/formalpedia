-- Prove2me | solution 1 for DynApproxIdx.Main.native_realize_partition_from_tape
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:51:08.480179+00:00
-- url     : https://prove2.me/submissions/aaaf08f4-8aa7-491e-8664-443707a7e0d1

import Definitions.hex_50.hex_0d.Def_DynApproxIdx_Main_NativeRealizeArmPartition
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringPassInput NumericParsePass NativeNumericFormation NativeOrderedLookup SignatureArena OrderedNameTable
open NativeReadyPartitionInvocation NativeRealizeArmPartition
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem keepKnown {w : ℕ} (p : Planes) (perm temp : Cache) (ω : ℕ→BitVec w) (xs : List ℕ) (coin i : ℕ) (v : Bool)
    (h:temp i=some v) : (visit p perm ω xs temp coin).cache i=some v := by
  induction xs generalizing temp coin with
  | nil=>exact h
  | cons x xs ih=>
    rw [visit]
    apply ih
    by_cases same:x=i
    · subst x
      cases a:perm i <;> simp [a,chosen,h]
    · split <;> simp [h,Function.update_of_ne (Ne.symm same)]

private theorem hasChoice {w : ℕ} (p : Planes) (perm temp : Cache) (ω : ℕ→BitVec w) (xs : List ℕ) (coin i : ℕ) (h:i∈xs) :
    ∃v,(perm i).or ((visit p perm ω xs temp coin).cache i)=some v := by
  induction xs generalizing temp coin with
  | nil=>cases h
  | cons x xs ih=>
    rw [visit]
    rcases List.mem_cons.mp h with same|later
    · subst x
      cases base : perm i with
      | some b=>exact ⟨b,by simp [base]⟩
      | none=>
        let v:=chosen (temp i) (ω coin)
        have keep := keepKnown p perm (Function.update temp i (some v)) ω xs (coin+draws (temp i)) i v (by simp)
        exact ⟨v,by simpa [base,v] using keep⟩
    · exact ih _ _ later

private theorem partitionAgrees (a : Invocation) (side : ℕ→Bool) (nd : a.vocab.Nodup)
    (i : ℕ) (x : ParseSymbol) (hit : a.vocab[i]?=some x) :
    side i=true ↔ x∈partition a side := by
  obtain ⟨ib,eq⟩:=List.getElem?_eq_some_iff.mp hit
  have idx : a.vocab.idxOf x=i := by rw [←eq];exact nd.idxOf_getElem i ib
  have mem : x∈a.vocab := eq ▸ List.getElem_mem ib
  simp [partition,mem,idx]

theorem solution : NativeRealizeArmPartition.Spec := by
  intro R w N topLog a p perm temp ω c layout ready
  let v:=visit p perm ω (a.job.plan.items.map Prod.fst) temp c.coinPos
  let side:=fun i=>((perm i).or (v.cache i)).getD false
  let b:=replace a side
  let s:=hypothetical a (TemporarySideJournal.observe c)
  let d:=hypothetical b (TemporarySideJournal.observe c)
  change b.ready R d ∧ Disjoint b p N topLog ∧ _
  refine ⟨?_,layout,?_⟩
  · have tr:=layout
    obtain ⟨heap,wp,leftP,rightP,sd,hd,td,hq,tq,qs,qf⟩:=tr
    change a.ready R s at ready
    obtain ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,memHeap,scratch,cap,r62,r63,rec,⟨root,hw,tree⟩,
      lp,rp,la,rb,lr,rr,le,re,lh,rh,oldPlane,model,widths,choice,fit⟩:=ready
    have oldGood:=good
    obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=oldGood
    have same (i : ℕ) (outside:i < a.job.plan.sideBase ∨ a.job.plan.dst ≤ i) : d.mem i=s.mem i := by
      have n : ¬(a.job.plan.sideBase ≤ i ∧ i < a.job.plan.sideBase+a.job.plan.radix) := by omega
      simp [d,s,b,replace,hypothetical,n]
    have newInst := arrChange rec (m':=d.mem) (fun i near _=>same i (.inr (by omega)))
    have newWords := arrChange hw (m':=d.mem) (fun i near _=>same i (.inr (by omega)))
    have newTree:=optTransport _ (s.put 50 root) (d.put 50 root) 50 50 tree le_rfl (by simp [NatState.put])
      (fun i near far=>by rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega),same i (.inl (by omega))])
    have transfer (xs : List ℕ) (p : ℕ) (room:p+6*xs.length ≤ a.job.plan.sideBase) (h:Handles s.mem p xs) : Handles d.mem p xs := by
      induction xs generalizing p with
      | nil=>trivial
      | cons x xs ih=>
        simp only [List.length_cons] at room
        exact ⟨(same _ (.inl (by omega))).trans h.1,ih _ (by omega) h.2⟩
    have plane (x : Packet) (hit:x∈a.job.plan.items) : d.mem (a.job.plan.widthBase+x.1)=a.job.w x.1 ∧
        d.mem (a.job.plan.sideBase+x.1)=NativeSubstringPassInput.flag side x.1 := by
      have id := (valid x hit).1
      refine ⟨(same _ (.inl (by omega))).trans (oldPlane x hit).1,?_⟩
      change (if a.job.plan.sideBase ≤ a.job.plan.sideBase+x.1 ∧ a.job.plan.sideBase+x.1 < a.job.plan.sideBase+a.job.plan.radix then
        NativeSubstringPassInput.flag side (a.job.plan.sideBase+x.1-a.job.plan.sideBase) else _) = _
      rw [if_pos (by omega),Nat.add_sub_cancel_left]
    exact ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,memHeap,scratch,cap,
      (same _ (.inl (by omega))).trans r62,(same _ (.inl (by omega))).trans r63,newInst,⟨root,newWords,newTree⟩,
      lp,rp,la,rb,lr,rr,le,re,transfer _ _ leftP lh,transfer _ _ rightP rh,plane,model,widths,fun _ i x hit=>partitionAgrees a side model.2.1 i x hit,fit⟩
  · intro d hit
    change (perm d.1).or (v.cache d.1)=some (side d.1)
    obtain ⟨val,ch⟩:=hasChoice p perm temp ω (a.job.plan.items.map Prod.fst) c.coinPos d.1 (List.mem_map.mpr ⟨d,hit,rfl⟩)
    have c0 : (perm d.1).or (v.cache d.1)=some val := ch
    have eq : side d.1=val := by change ((perm d.1).or (v.cache d.1)).getD false=val;rw [c0];rfl
    rw [eq];exact c0
