-- Prove2me | solution 1 for DynApproxIdx.Main.native_resume_compression_after_partition_preparation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:45:40.107603+00:00
-- url     : https://prove2.me/submissions/8f4006e1-3ed4-4c10-be4b-1a3c2b7f7dec

import Definitions.hex_02.hex_9b.Def_DynApproxIdx_Main_NativeReadyPartitionInvocation
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringPassInput NumericParsePass NativeNumericFormation NativeOrderedLookup SignatureArena OrderedNameTable
open NativeReadyPartitionInvocation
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
private theorem loggedAt {w : ℕ} (p : Planes) (N : ℕ) (perm temp : Cache) (ω : ℕ→BitVec w) (coin : ℕ)
    (xs : List ℕ) (fit : ∀i∈xs,i<N) (geo:p.querySide ≤ p.queryFlag) :
    ∀i∈(visit p perm ω xs temp coin).log,p.querySide ≤ i := by
  induction xs generalizing temp coin with
  | nil=>intro i h;cases h
  | cons x xs ih=>
    intro i hi
    rw [visit] at hi
    rcases List.mem_append.mp hi with h|h
    · cases ha:perm x <;> cases ht:temp x <;> simp [extra,ha,ht] at h
      rcases h with rfl|rfl <;> omega
    · apply ih _ _ (fun j hj=>fit _ (List.mem_cons_of_mem _ hj)) _ h

theorem solution : NativeReadyPartitionInvocation.Spec := by
  intro R w N topLog a p perm temp ω s d pos space ready
  dsimp only
  intro fits frame d62 d63 bits
  let vi:=hypothetical a (TemporarySideJournal.observe s)
  let v:=visit p perm ω (a.job.plan.items.map Prod.fst) temp s.coinPos
  obtain ⟨heap,wp,leftP,rightP,sd,hd,td,hq,tq,qs,qf⟩:=space
  change a.ready R vi at ready
  obtain ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,memHeap,scratch,cap,r62,r63,rec,⟨root,hw,tree⟩,
    lp,rp,la,rb,lr,rr,le,re,lh,rh,plane,model,widths,choice,fit⟩:=ready
  change a.job.plan.good R a.job.w at good
  obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=good
  have itemFit (i : ℕ) (h:i∈a.job.plan.items.map Prod.fst) : i<N := by
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h;exact fits b hb
  have logs (i : ℕ) (h:i∈v.log) : p.querySide ≤ i := loggedAt p N perm temp ω s.coinPos _ itemFit (by omega) i h
  have stable (i : ℕ) (lo:128 ≤ i) (rg:i < a.job.plan.sideBase ∨ a.job.plan.dst+3*a.job.plan.items.length ≤ i) (high:i < p.querySide) :
      (TemporarySideJournal.observe d).mem i=vi.mem i := by
    have same := frame i lo (by omega) (fun j hit=>by
      have ij : j<a.job.plan.radix := by obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hit;exact (valid b hb).1
      omega) (.inl (by omega)) (fun h=>by have :=logs i h;omega)
    have no : ¬(a.job.plan.sideBase ≤ i ∧ i < a.job.plan.sideBase+a.job.plan.radix) := by omega
    exact (congrArg BitVec.toNat same).trans (by simp [vi,hypothetical,no,TemporarySideJournal.observe])
  have reg (j : ℕ) (lo:j<64) (eq:d.mem j=s.mem j) : (TemporarySideJournal.observe d).mem j=vi.mem j := by
    have no : ¬(a.job.plan.sideBase ≤ j ∧ j<a.job.plan.sideBase+a.job.plan.radix) := by omega
    exact (congrArg BitVec.toNat eq).trans (by simp [vi,hypothetical,no,TemporarySideJournal.observe])
  have ht := arrChange hw (m':=(TemporarySideJournal.observe d).mem) (fun i near far=>by change i<a.header+7 at far;exact stable i (by omega) (.inr (by omega)) (by omega))
  have rec' := arrChange rec (m':=(TemporarySideJournal.observe d).mem) (fun i near far=>by
    change i<a.instruction+8 at far
    exact stable i (by omega) (.inr (by omega)) (by omega))
  have dt:=optTransport _ (vi.put 50 root) ((TemporarySideJournal.observe d).put 50 root) 50 50 tree le_rfl (by simp [NatState.put])
    (fun i near far=>by rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega),stable i near (.inl (by omega)) (by omega)])
  have transfer (xs : List ℕ) (b : ℕ) (low:128 ≤ b) (up:b+6*xs.length≤a.job.plan.sideBase) (h:Handles vi.mem b xs) : Handles (TemporarySideJournal.observe d).mem b xs := by
    induction xs generalizing b with
    | nil=>trivial
    | cons hd tl ih=>
      simp only [List.length_cons] at up
      exact ⟨(stable (b+5) (by omega) (.inl (by omega)) (by omega)).trans h.1,ih _ (by omega) (by omega) h.2⟩
  have widths' (b : Packet) (h:b∈a.job.plan.items) : (TemporarySideJournal.observe d).mem (a.job.plan.widthBase+b.1)=a.job.w b.1 ∧
      (TemporarySideJournal.observe d).mem (a.job.plan.sideBase+b.1)=flag a.job.side b.1 := by
    have within := (valid b h).1
    refine ⟨(stable _ (by omega) (.inl (by omega)) (by omega)).trans (plane b h).1,?_⟩
    change (d.mem (a.job.plan.sideBase+b.1)).toNat=_
    rw [(bits b h).2]
    cases hbit : a.job.side b.1 <;> simp [word,NativeSubstringPassInput.flag,hbit,pos]
  exact ⟨⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,
    memHeap,scratch,cap,(reg 62 (by decide) d62).trans r62,(reg 63 (by decide) d63).trans r63,rec',⟨root,ht,dt⟩,
    lp,rp,la,rb,lr,rr,le,re,transfer _ _ leftLow leftP lh,transfer _ _ rightLow rightP rh,widths',model,widths,choice,fit⟩
