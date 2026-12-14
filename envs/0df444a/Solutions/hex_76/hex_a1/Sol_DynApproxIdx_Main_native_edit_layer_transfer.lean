-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_transfer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:38:21.453522+00:00
-- url     : https://prove2.me/submissions/e97a11f6-1a88-4ad9-9059-6095068f20a7

import Definitions.hex_70.hex_c5.Def_DynApproxIdx_Main_NativeEditLayerTransfer
import Theorems.hex_25.hex_3a.Thm_DynApproxIdx_Main_native_sample_both_serialized_parent_windows
import Theorems.hex_ea.hex_25.Thm_DynApproxIdx_Main_native_relay_commit_edit_patch
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_78.hex_fb.Thm_DynApproxIdx_Main_native_emit_old_and_new_patch_windows
import Theorems.hex_c2.hex_98.Thm_DynApproxIdx_Main_native_prepare_and_save_patch_origin
import Theorems.hex_32.hex_f9.Thm_DynApproxIdx_Main_native_advance_edit_patch_header
open DynBrooks DynApproxIdx.Main RangeTree.RAM
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel


namespace Emission
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController DualPatchFringes NativeEditFringes NativePatchWindowLoad NativeExecutePatchPair
open NativeMeasuredSplice OrderedNameTable NativeRunBoundaries NativeNumericFormation NativeNumericBatch NativeInternedParsePass NumericParsePass MeasuredParseEndpoints NativeEmitParentPatch

set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem observed {w : ℕ} (s : Config w) : Matches (FixedScaleController.observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem progress {w : ℕ} {P : Program} {ω : ℕ→BitVec w} {s : Config w} {n : ℕ}
    (o : ∀j<n,¬IsCompleted P (run P ω s j)) (b : ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑j) :
    Progress P ω s n 0 := ⟨o,fun i hi=>by simpa using (b i hi).trans (add_le_add le_rfl (by exact_mod_cast hi))⟩

private theorem joinCoin {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m : ℕ)
    (a : ∀i ≤ n,(run P ω s i).coinPos=s.coinPos)
    (b : ∀i ≤ m,(run P ω (run P ω s n) i).coinPos=(run P ω s n).coinPos) :
    ∀i ≤ n+m,(run P ω s i).coinPos=s.coinPos := by
  intro i hi
  by_cases first:i ≤ n
  · exact a i first
  rw [show i=n+(i-n) by omega,splitTime]
  exact (b _ (by omega)).trans (a n le_rfl)

private theorem targetOld (op : FragmentPass) (name : ParseSymbol→ℕ) (pre suf sb sa : Tokens) (mid last : ℕ) (ids : List ℕ) :
    (window (edges op name pre suf) mid last ids sb).target (edges op name pre suf)=(LocalParseSplice.lift op (info op pre) (info op suf) sb sa).old := by
  cases op <;> rfl
private theorem targetNew (op : FragmentPass) (name : ParseSymbol→ℕ) (pre suf sb sa : Tokens) (mid last : ℕ) (ids : List ℕ) :
    (window (edges op name pre suf) mid last ids sa).target (edges op name pre suf)=(LocalParseSplice.lift op (info op pre) (info op suf) sb sa).new := by
  cases op <;> rfl

private theorem packedLength (t : Table) (rs : List Item) : (pack t rs).1.length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons r rs ih=>simp [pack,ih]

private theorem emitRows : ∀ (σ bits pc B root : ℕ) (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow) (x : Table) (done : Finset ℕ)
    (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (i bo bn lo ln : ℕ) (before after : List ℕ) (sb sa : Tokens)
    (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (L : List ParseSymbol) (P : Program) (ω : ℕ→BitVec bits) (c : Config bits),
  let pre:=(sequence dec (form x)).take i
  let suf:=(sequence dec (form x)).drop (i+before.length)
  let e:=edges op name pre suf
  let old:=window e bo lo before sb
  let fresh:=window e bn ln after sa
  let patch:=LocalParseSplice.lift op (info op pre) (info op suf) sb sa
  a.R=cap σ → DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after w side (observe c) →
  NativePrepareEditPatchBuffers.origin op x dec i < a.R →
  8*((NativePrepareEditPatchBuffers.program op).degree+1)*Nat.clog 2 (σ+3) ≤ bits →
  WordWidth σ bits e →
  (∀u:Config bits,NativePrepareEditPatchBuffers.Result op U i bo bn x dec name before after w side (observe c) (observe u) →
    Ready σ B top root .old e old w side t L u ∧ ReadyAfterOld σ B top e old fresh w side t L u) →
  At P pc (code pc op) → c.pc=pc →
  ∃ (cost wo wn startOld startNew _rootOld rootNew : ℕ) (L' L'' : List ParseSymbol),
    let rowsOld:=old.rows e side
    let t':=(pack t rowsOld).2
    let rowsNew:=fresh.rows e side
    let t'':=pack t' rowsNew
    let d:=run P ω c cost
    cost ≤ ((NativePrepareEditPatchBuffers.program op).emit.size+2)*NativePrepareEditPatchBuffers.budget x+
      NativeExecutePatchWindow.budget .old e.mode (count t+old.size e) (old.size e)+
      NativeExecutePatchWindow.budget .new e.mode (count t'+fresh.size e) (fresh.size e) ∧
    wo ≤ wordCharge (count t+old.size e)*(old.size e) ∧ wn ≤ wordCharge (count t'+fresh.size e)*(fresh.size e) ∧
    startOld+6*rowsOld.length=lo ∧ startNew+6*rowsNew.length=ln ∧
    d.pc=endAt pc op ∧ L <+: L' ∧ L' <+: L'' ∧ models t' L' ∧ models t''.2 L'' ∧
    (d.mem savedOrigin).toNat=patch.start ∧ (d.mem NativePatchWindowCommit.topField).toNat=top+wo+wn ∧
    (d.mem NativePatchWindowCommit.rootField).toNat=rootNew ∧
    (d.mem (startField .old)).toNat=startOld ∧ (d.mem (startField .old+1)).toNat=patch.old.length ∧
    (d.mem (startField .new)).toNat=startNew ∧ (d.mem (startField .new+1)).toNat=patch.new.length ∧
    wordsAt (observe d).mem startOld (named w t rowsOld) ∧ wordsAt (observe d).mem startNew (named w t' rowsNew) ∧
    spells L' (pack t rowsOld).1 patch.old ∧ spells L'' t''.1 patch.new ∧
    spans w rowsOld patch.old ∧ spans w rowsNew patch.new ∧
    (∀i,kept U bo bn before.length after.length i → i≠savedOrigin →
      (i < top ∨ top+wo+wn ≤ i) → (i < startOld ∨ lo ≤ i) → (i < startNew ∨ ln ≤ i) →
      i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField .old → i≠startField .old+1 →
      i≠startField .new → i≠startField .new+1 → d.mem i=c.mem i) ∧
    d.input=c.input ∧ d.output=c.output ∧ (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      (run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑cost := by
  intro σ bits pc B root op a D j H top U row x done dec name i bo bn lo ln before after sb sa w side t L P ω c pre suf e old fresh patch radix input origin wide0 wide1 begin here entry
  let s:=FixedScaleController.observe c
  obtain ⟨room,k,z,kt,tr,prep⟩:=native_prepare_and_save_patch_origin op a D j H top U row x done dec name i bo bn before after w side s input origin
  rw [radix] at tr
  obtain ⟨n,nt,npc,linked,live0,peak0⟩:=native_command_link _ room σ bits wide0 s z k tr P ω pc c entry (leftAt here) (observed c)
  let u:=run P ω c n
  have actual : NativePrepareEditPatchBuffers.Result op U i bo bn x dec name before after w side s (observe u) := by
    obtain ⟨zi,zo,rec,orig,left,right,frame⟩:=prep
    have regs (i : ℕ) (small : i<64) : (observe u).mem i=z.mem i := linked.mem i (.inl small)
    have high (i : ℕ) (lo:128 ≤ i) : (observe u).mem i=z.mem i := linked.mem i (.inr lo)
    have carry (mid field : ℕ) (xs : List ℕ) (a b : Edge) (low:131 ≤ mid) (hf:128 ≤ field) (old : span z.mem field mid w side a b xs) :
        span (observe u).mem field mid w side a b xs := by
      refine ⟨(high _ hf).trans old.1,(high _ (by omega)).trans old.2.1,?_⟩
      intro i hi
      have al : a.toList.length ≤ 1 := by cases a <;> simp
      exact (high _ (by omega)).trans (old.2.2 i hi)
    obtain ⟨a,b,c0,d,r⟩:=rec
    refine ⟨linked.input.trans zi,linked.output.trans zo,⟨(regs 48 (by decide)).trans a,(regs 49 (by decide)).trans b,(regs 62 (by decide)).trans c0,
      (regs 63 (by decide)).trans d,(regs 50 (by decide)).trans r⟩,(high _ (by decide)).trans orig,
      carry _ _ _ _ _ input.oldWindow.1 (by decide) left,carry _ _ _ _ _ input.newWindow.1 (by decide) right,?_⟩
    exact fun i h no=>(high i h.1).trans (frame i h no)
  obtain ⟨oldReady,newReady⟩:=begin u actual
  have afterAt0:=afterAt (A:=(NativePrepareEditPatchBuffers.program op).emit.code pc) (B:=NativeExecutePatchPair.code (compressAt pc op) (NativeParseInfo.kind op)) here
  rw [blen] at afterAt0
  let t':=(pack t (old.rows e side)).2
  obtain ⟨m,wo,wn,so,sn,ro,rn,L',L'',g0,g1,v,mt,mpc,oldPost,newPost,as0,ac0,rows0,di,doo,frame,live1,peak1⟩:=
    native_emit_old_and_new_patch_windows σ bits B top root (compressAt pc op) e old fresh w side t L P ω u oldReady newReady wide1 afterAt0 npc
  let d:=run P ω u m
  have first : old.target e=patch.old := targetOld op name pre suf sb sa bo lo before
  have second : fresh.target e=patch.new := targetNew op name pre suf sb sa bn ln after
  obtain ⟨wt0,pre0,model0,spell0,_,measure0,_,st0,end0,_,_,_,_,_,_,_,_⟩:=oldPost
  obtain ⟨wt1,pre1,model1,spell1,_,measure1,_,st1,end1,_,_,tp,rt,as1,ac1,rows1,_⟩:=newPost
  have hlo : 157 < top := oldReady.2.1
  have oldLo : 157 < so := by have H:=oldReady.1;omega
  have bnLo : 157 < fresh.source := by
    have no := input.newBeyond
    have Ulo : 192 ≤ U := by
      have h := input.sourceFloor
      have u := input.sourceCapacity
      have e := input.heapLimit
      have d := input.directory
      unfold DirectoryParseRepair.minSource at h
      omega
    have n : e.lower.toList.length ≤ 1 := by cases h:e.lower <;> simp
    change 157 < bn-3*e.lower.toList.length
    unfold scratch at no
    omega
  have newLo : 157 < sn := by omega
  have save : (d.mem savedOrigin).toNat=patch.start := by
    have f : d.mem savedOrigin=u.mem savedOrigin := frame _ (by decide) (.inl (by change 155<top;omega)) (.inl (by change 155<so;omega))
      (.inl (by change 155<sn;omega)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (congrArg BitVec.toNat f).trans actual.2.2.2.1
  have l0 : (old.rows e side).length=patch.old.length := (packedLength t _).symm.trans (spell0.length_eq.trans (congrArg List.length first))
  have l1 : (fresh.rows e side).length=patch.new.length := (packedLength t' _).symm.trans (spell1.length_eq.trans (congrArg List.length second))
  have q0 := progress (fun j hi=>(live0 j hi).2.2) (fun j hi=>(peak0 j hi).2)
  have q1 : Progress P ω u m 0 := ⟨live1,fun j hi=>by simpa using (peak1 j hi).2⟩
  have prog:=join P ω c n m 0 0 q0 q1
  have coins:=joinCoin P ω c n m (fun j hi=>(peak0 j hi).1) (fun j hi=>(peak1 j hi).1)
  refine ⟨n+m,wo,wn,so,sn,ro,rn,L',L'',?_⟩
  dsimp only
  rw [splitTime P ω c n m]
  refine ⟨by have nn:=nt.trans (Nat.mul_le_mul_left _ kt);omega,wt0,wt1,end0,end1,mpc,pre0,pre1,model0,model1,save,tp,rt,as0,ac0.trans l0,as1,ac1.trans l1,
    rows0,rows1,by simpa only [first] using spell0,by simpa only [second] using spell1,by simpa only [first] using measure0,by simpa only [second] using measure1,
    ?_,di.trans actual.1,doo.trans actual.2.1,prog.1,fun i hi=>⟨coins i hi,by simpa using prog.2 i hi⟩⟩
  intro j kept saved h s0 s1 f0 f1 p0 p1 p2 p3
  have before := actual.2.2.2.2.2.2 j kept saved
  exact (frame j kept.1 h s0 s1 f0 f1 p0 p1 p2 p3).trans (BitVec.eq_of_toNat_eq before)

end Emission
namespace Finish
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open FixedScaleController DirectoryParseRepair NativePatchWindowLoad NativeNumericFormation NativePermanentSideArguments NativeFinishEditPatch
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
private theorem sideLength (pc : ℕ) : pc+(NativeReadSideBatch.code pc).length=NativeReadSideBatch.endAt pc := by
  rw [NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,
    NativeMaterializedQuerySide.code,List.length_append,blen,TemporarySideJournal.lookupCode,List.length_append,blen]
  change _+(4+(TemporarySideJournal.route.emit.size+12+NativeMaterializedQuerySide.save.emit.size)+NativeReadSideBatch.advance.emit.size+1)=_
  unfold NativeReadSideBatch.endAt NativeReadSideBatch.afterAdvance NativeReadSideBatch.afterLookup NativeReadSideBatch.oneAt NativeMaterializedQuerySide.lookupEnd
  omega

private theorem fullLength (pc : ℕ) (x : Window) : pc+(NativePermanentPatchSides.code pc x).length=NativePermanentPatchSides.endAt pc x := by
  rw [NativePermanentPatchSides.code,NativePermanentSidePackets.code,List.length_append,List.length_append,blen,blen]
  have h:=sideLength (NativePermanentSidePackets.scanAt (NativePermanentPatchSides.scanAt pc x))
  change _=NativePermanentPatchSides.endAt pc x at h
  unfold NativePermanentSidePackets.scanAt NativePermanentPatchSides.scanAt at h ⊢
  omega

private theorem pairLength (pc : ℕ) : pc+(NativePermanentPatchSidePair.code pc).length=NativePermanentPatchSidePair.endAt pc := by
  have h:=fullLength pc .old
  have h':=fullLength (NativePermanentPatchSidePair.newAt pc) .new
  change (NativePermanentPatchSidePair.newAt pc)+_=NativePermanentPatchSidePair.endAt pc at h'
  change _=NativePermanentPatchSidePair.newAt pc at h
  rw [NativePermanentPatchSidePair.code,List.length_append]
  omega

open DynApproxIdx.Main.NativeEditLayerTransfer
open NativePatchRelay NativeInternedParsePass

private theorem journalBound {w R N base : ℕ} (p : Planes) (ω : ℕ→BitVec w)
    (ids : List ℕ) (cache : Cache) (c : ℕ) (lay : TemporarySideJournal.Layout R N base p)
    (fit : ∀ i∈ids,i<N) :
    ∀ j∈(visit p NativePermanentSidePackets.emptyCache ω ids cache c).log, j < base := by
  induction ids generalizing cache c with
  | nil => simp [visit]
  | cons i ids ih =>
    have hi:=fit i (by simp)
    intro j h
    rw [visit] at h
    rcases List.mem_append.mp h with h | h
    · have hq:=lay.qside
      have hf:=lay.qflag
      simp only [extra] at h
      split_ifs at h
      · simp at h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        omega
    · exact ih _ _ (fun k hk=>fit k (List.mem_cons_of_mem _ hk)) j h

private theorem finishRows : ∀ (σ w N base pc : ℕ) (a : RowUpdate) (b : RelayData) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  let p:=W.planes
  let trace:=visit p NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
  let side:=fun i=>(trace.cache i).getD false
  a.arena.R=cap σ → NativePermanentPatchSides.Ready σ N base a.U b.oldSrc .old b.oldIDs W cache c →
  NativePermanentPatchSidePair.ReadyAfterOld σ N base a.U b.newSrc b.oldIDs b.newIDs W cache ω c → (∀i∈(b.oldIDs++b.newIDs),i<N) →
  (∀i,i<N → Safe a b (p.querySide+i) ∧ Safe a b (p.queryFlag+i)) →
  8*((NativeRelayCommitPatch.program a.mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
  (∀u:Config w,u.coinPos=trace.coins → cached u.mem p.querySide p.queryFlag N trace.cache →
    (∀i,128 ≤ i → NativePermanentPatchSidePair.Protected W (b.oldIDs++b.newIDs) trace.log i → u.mem i=c.mem i) →
    RelayReady a b W side (TemporarySideJournal.observe u)) →
  Separation N base a b W →
  At P pc (NativeFinishEditPatch.code pc a.mode) → c.pc=pc →
  ∃ (cost words : ℕ) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    cost ≤ budget a b ∧ words ≤ NativeRelayCommitPatch.charge a.layers ∧
    let d:=run P ω c cost
    (∀i, i<6*b.newRows.length → d.mem (b.newSrc+i)=c.mem (b.newSrc+i)) ∧
    (∀i∈b.oldIDs++b.newIDs, ∃v, trace.cache i=some v ∧ d.mem (W.side+i)=word v) ∧
    d.pc=NativeFinishEditPatch.endAt pc a.mode ∧ d.coinPos=trace.coins ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    DirectoryParseRepair.Output a.mode a.arena a.pass a.layers a.table a.top words a.row a.result a.old done beforeCommit commitOut ∧
    Matches start (view d) ∧ start.mem passCell=a.pass+1 ∧ start.mem (header+8)=a.top+words ∧ start.mem (header+4)=a.table ∧ start.mem (header+5)=a.layers ∧
    start.mem cutCell=b.rank ∧ start.mem removeCell=b.oldRows.length ∧ start.mem arrayCell=b.newSrc ∧ start.mem lengthCell=b.newRows.length ∧
    (∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → start.mem i=commitOut.mem i) ∧
    (∀l r,l<a.layers → rowAt commitOut.mem a.table l r → rowAt start.mem a.table l r) ∧
    wordsAt start.mem b.oldDst (source (spelling b.L') side b.oldIDs) ∧ wordsAt start.mem b.newDst (source (spelling b.L'') side b.newIDs) ∧
    widthPlane (DualPatchFringes.widths a.U) start.mem b.L'' ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      usedCells (run P ω c i) ≤ usedCells c+↑cost+↑(7*(b.oldIDs.length+b.newIDs.length)) := by
  intro σ w N base pc a b W cache P ω c p trace side cap start next fit safe wide begin sep here entry
  obtain ⟨n,nt,point,coins,updated,empty,bits,ui,uo,frame,live0,peak0⟩:=native_sample_both_serialized_parent_windows σ w N base a.U b.oldSrc b.newSrc pc b.oldIDs b.newIDs W cache P ω c
    start next fit (leftAt here) entry
  let u:=run P ω c n
  let s:=TemporarySideJournal.observe u
  obtain ⟨first,second,h0,h1,h2,ready⟩:=begin u coins updated frame
  obtain ⟨room,k,words,y,z,d,done,kt,wt,tr,output,pas,heap,dir,depth,cut,rem,array,len,controls,rows,oldBuf,newBuf,widths,di,doo,after⟩:=
    native_relay_commit_edit_patch a.mode a.arena a.pass a.layers a.table a.top a.U a.source a.row a.original a.cut a.remove
      a.widths a.sides a.rows a.old b.rank b.oldRows.length b.newSrc b.newRows.length b.oldSrc b.oldDst b.newSrc b.newDst W.side b.widths side b.table
      b.oldRows b.newRows b.L b.L' b.L'' b.symbols b.more s first second h0 h1 h2 ready
  rw [cap] at tr
  have relayCode:=afterAt (A:=NativePermanentPatchSidePair.code pc) (B:=(NativeRelayCommitPatch.program a.mode).emit.code (relayAt pc)) here
  rw [pairLength] at relayCode
  obtain ⟨m,mt,finish,link,inside,peak⟩:=native_command_link _ room σ w wide s d k tr P ω (relayAt pc) u point relayCode (show Matches (TemporarySideJournal.observe u) (view u) from ⟨fun _ _=>rfl,rfl,rfl⟩)
  let q:=run P ω u m
  have keep (i:ℕ) (hi:Safe a b i) : q.mem i=u.mem i := by
    obtain ⟨bound,a0,a1,a2,a3,a4⟩:=hi
    exact BitVec.eq_of_toNat_eq ((link.mem i (.inr bound)).trans (after i a0 a1 a2 a3 a4))
  have retained : cached q.mem p.querySide p.queryFlag N trace.cache := by
    intro j valid
    obtain ⟨l,r⟩:=safe j valid
    exact copyCell (trace.cache j) (keep _ l) (keep _ r) (updated j valid)
  have p1 : Progress P ω c n (7*(b.oldIDs.length+b.newIDs.length)) := ⟨live0,peak0⟩
  have p2 : Progress P ω u m 0 := ⟨fun i hi=>(inside i hi).2.2,fun i hi=>by
    simpa using (peak i hi).2.trans (add_le_add le_rfl (by exact_mod_cast hi))⟩
  have all := join P ω c n m (7*(b.oldIDs.length+b.newIDs.length)) 0 p1 p2
  have time : n+m ≤ budget a b := by
    have h:=mt.trans (Nat.mul_le_mul_left _ kt)
    unfold budget
    omega
  refine ⟨n+m,words,d,y,z,done,time,wt,?_⟩
  dsimp only
  rw [splitTime P ω c n m]
  refine ⟨?_,?_,finish,(peak m le_rfl).1.trans coins,retained,output,link,pas,heap,dir,depth,cut,rem,array,len,controls,rows,oldBuf,newBuf,widths,
    link.input.trans (di.trans ui),link.output.trans (doo.trans uo),all.1,by simpa using all.2⟩

  · intro j hj
    obtain ⟨_,base128,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lay,_,_,_,wEnd,_⟩:=start
    have hl:=sep.lower
    have hu:=sep.upper
    have pk:=sep.packets
    have fst:=sep.first
    have snd:=sep.second
    have widths:=sep.widths
    have qEnd:=lay.qflag
    have qSide:=lay.qside
    have pEnd:=lay.pflag
    have pSide:=lay.pside
    have floor:=lay.floor
    have high:=h2
    change TemporarySideJournal.Layout (RangeTree.RAM.cap σ) N base p at lay
    have js : Safe a b (b.newSrc+j) := by
      refine ⟨by omega,by omega,Or.inr (by omega),Or.inr (by omega),?_,?_⟩
      · intro i hi
        have := fit i (List.mem_append_left _ hi)
        omega
      · intro i hi
        have := fit i (List.mem_append_right _ hi)
        omega
    refine (keep _ js).trans (frame _ js.1 ?_)
    refine ⟨Or.inr (by rw [List.length_append];omega),?_,Or.inl (by omega),?_⟩
    · intro i hi
      have := fit i hi
      omega
    · intro hm
      have := journalBound p ω _ cache c.coinPos lay fit _ hm
      omega
  · intro i hi
    obtain ⟨v,hv,bit⟩:=bits i hi
    exact ⟨v,hv,(keep _ (safe _ (fit i hi)).1).trans bit⟩

end Finish
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair NativePatchWindowLoad
open NativePermanentSideArguments NativeAdvanceEditPatchHeader NativeFinishEditPatch NativeExecuteEditLayer
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem observed {w : ℕ} (s : Config w) : Matches (TemporarySideJournal.observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem parentLength (pc : ℕ) (op : FragmentPass) : pc+(NativeEmitParentPatch.code pc op).length=NativeEmitParentPatch.endAt pc op := by
  have winLen (pc : ℕ) (x : Window) (mode : NativeNumericFormation.Pass) :
      pc+(NativeExecutePatchWindow.code pc x mode).length=NativeExecutePatchWindow.endAt pc x mode := by
    simp only [NativeExecutePatchWindow.code,NativeExecutePatchWindow.endAt,NativeExecutePatchWindow.commitAt,NativeExecutePatchWindow.emissionAt,List.length_append,blen]
    omega
  let p:=NativeEmitParentPatch.compressAt pc op
  let mode:=NativeParseInfo.kind op
  have h:=winLen p .old mode
  have h':=winLen (NativeExecutePatchPair.newAt p mode) .new mode
  change _=NativeExecutePatchPair.newAt p mode at h
  change _=NativeEmitParentPatch.endAt pc op at h'
  simp only [NativeEmitParentPatch.code,NativeExecutePatchPair.code,List.length_append,blen]
  change pc+((NativePrepareEditPatchBuffers.program op).emit.size+((NativeExecutePatchWindow.code p .old mode).length+
    (NativeExecutePatchWindow.code (NativeExecutePatchPair.newAt p mode) .new mode).length))=_
  change pc+(NativePrepareEditPatchBuffers.program op).emit.size+_=NativeExecutePatchPair.newAt p mode at h
  omega

open NativeEditLayerTransfer NativeReplacementTree

private theorem rowData (width : ℕ→ℕ) (t : OrderedNameTable.Table) (rs : List NumericParsePass.Item) :
    (namedRows t rs).map Prod.snd=(NumericParsePass.pack t rs).1 ∧
    (namedRows t rs).length=rs.length ∧
    buffer width (namedRows t rs)=NativeNumericBatch.named width t rs ∧
    (buffer width (namedRows t rs)).length=6*rs.length := by
  induction rs generalizing t with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨ids,len,buf,size⟩:=ih (NumericParsePass.put t x).2
    have six : (rowWords width (x,(NumericParsePass.put t x).1)).length=6 := by
      cases x with
      | keep => rfl
      | make key => cases key <;> rfl
    simp only [namedRows,NumericParsePass.pack,List.map_cons,List.length_cons,ids,len]
    refine ⟨trivial,trivial,?_,?_⟩
    · simp only [buffer,List.flatMap_cons] at buf ⊢
      rw [buf,NativeNumericBatch.named]
      rfl
    · simp only [buffer,List.flatMap_cons,List.length_append,six] at size ⊢
      omega

theorem solution : NativeEditLayerTransfer.Spec := by
  intro σ w N base pc p W cache P ω c specs parent finish here entry
  let a:=p.current
  let s:=TemporarySideJournal.observe c
  obtain ⟨capEq,mode,h0,bFit,uFit,pFit,hb,hu,hp,wide⟩:=specs
  obtain ⟨z,tr,lo,hi,zi,zo,frame⟩:=native_advance_edit_patch_header.2.1 (cap σ) p.bank a.U a.pass s h0 bFit uFit pFit hb hu hp
  obtain ⟨n,nt,point,link,inside,peak⟩:=native_command_link _ native_advance_edit_patch_header.2.2.2.1 σ w wide s z 2 tr P ω pc c entry (leftAt here) (observed c)
  let u:=run P ω c n
  have frame0 : BankFrame p c u := ⟨(link.mem _ (.inr (by decide))).trans lo,(link.mem _ (.inr (by decide))).trans hi,(peak n le_rfl).1,
    fun i a b c=>BitVec.eq_of_toNat_eq ((link.mem i a).trans (frame i b c))⟩
  obtain ⟨prepare,origin,prepWide,emitWide,emitReady⟩:=parent u frame0
  have rest:=afterAt (A:=selectBank.emit.code pc) (B:=NativeEmitParentPatch.code (parentAt pc) p.op ++
    NativeFinishEditPatch.code (relayAt pc p.op) (NativeParseInfo.kind p.op)) here
  rw [blen] at rest
  change At P (parentAt pc) _ at rest
  obtain ⟨m,wo,wn,so,sn,ro,rn,L',L'',mt,wt0,wt1,end0,end1,pc1,p0,p1,midModel,finalModel,rank,cursor,tree,as0,ac0,as1,ac1,slab0,slab1,spell0,spell1,widths0,widths1,
    fullFrame,vi,vo,op1,pk1⟩:=Emission.emitRows σ w (parentAt pc) p.radix p.root p.op a.arena a.table a.pass a.layers a.top a.U a.row a.original a.old
      p.decode p.name a.cut p.oldMiddle p.newMiddle p.left.limit p.right.limit p.before p.after p.beforeTokens p.afterTokens a.widths a.sides p.dictionary p.vocabulary P ω u
      capEq prepare origin prepWide emitWide emitReady (leftAt rest) point
  let v:=run P ω u m
  let b:=p.relay so sn L' L''
  let e:=p.update wo wn
  have emitted : Emitted p b wo wn rn u v :=
    ⟨wt0,wt1,p0,p1,midModel,finalModel,rank,cursor,tree,as0,ac0,as1,ac1,slab0,slab1,spell0,spell1,widths0,widths1,fullFrame,(pk1 m le_rfl).1⟩
  obtain ⟨sep,start,next,fit,safe,rwide,rready⟩:=finish so sn wo wn rn L' L'' u v frame0 emitted end0 end1 ⟨n,m,rfl,rfl⟩
  have tail:=afterAt (A:=NativeEmitParentPatch.code (parentAt pc) p.op)
    (B:=NativeFinishEditPatch.code (relayAt pc p.op) (NativeParseInfo.kind p.op)) rest
  rw [parentLength] at tail
  have readyCode : At P (relayAt pc p.op) (NativeFinishEditPatch.code (relayAt pc p.op) e.mode) := by
    have same : e.mode=NativeParseInfo.kind p.op := mode
    rw [same];exact tail
  obtain ⟨l,words,g,beforeCommit,commitOut,done,lt,wordsCap,rowsKept,bitsKept,pc2,coins,cache',output,related,pass,heap,dir,depth,cut,rem,array,count,controls,rows,ob,nb,wb,di,doo,alive,space⟩:=
    Finish.finishRows σ w N base (relayAt pc p.op) e b W cache P ω v capEq start next fit safe rwide rready sep readyCode pc1
  have oldCoin : v.coinPos=c.coinPos := (pk1 m le_rfl).1.trans (peak n le_rfl).1
  rw [oldCoin] at coins cache' ob nb bitsKept
  have s0 : Progress P ω c n 0 := ⟨fun i hi=>(inside i hi).2.2,fun i hi=>by
    simpa using (peak i hi).2.trans (add_le_add le_rfl (by exact_mod_cast hi))⟩
  have s1 : Progress P ω u m 0 := ⟨op1,fun i hi=>by simpa using (pk1 i hi).2⟩
  have s2 : Progress P ω v l (7*(b.oldIDs.length+b.newIDs.length)) := ⟨alive,space⟩
  have restProg := join P ω u m l 0 (7*(b.oldIDs.length+b.newIDs.length)) s1 s2
  have prog := join P ω c n (m+l) 0 (0+7*(b.oldIDs.length+b.newIDs.length)) s0 restProg
  have time : n+(m+l) ≤ (selectBank.emit.size+2)*2+p.parentBudget+NativeFinishEditPatch.budget e b := by
    change m ≤ p.parentBudget at mt
    omega
  have end_ : (run P ω v l).pc=endAt pc p.op := by
    have same : e.mode=NativeParseInfo.kind p.op := mode
    rw [same] at pc2
    exact pc2
  refine ⟨n+(m+l),wo,wn,words,rn,so,sn,L',L'',u,v,g,beforeCommit,commitOut,done,?_,?_⟩
  · refine ⟨time,wordsCap,emitted,?_⟩
    dsimp only
    rw [splitTime P ω c n (m+l),splitTime P ω u m l]
    exact ⟨end_,coins,cache',output,related,pass,heap,dir,depth,cut,rem,array,count,controls,rows,ob,nb,wb,
      di.trans (vi.trans (link.input.trans zi)),doo.trans (vo.trans (link.output.trans zo)),prog.1,by simpa using prog.2⟩
  · dsimp only
    rw [splitTime P ω c n (m+l),splitTime P ω u m l]
    obtain ⟨ids,len,buf,size⟩:=rowData a.widths b.newTable b.newRows
    have low : 128 ≤ sn := by
      have h:=start.2.1
      exact h.trans sep.lower
    refine ⟨(related.mem _ (.inr (by decide : 128 ≤ arrayCell))).trans array,
      (related.mem _ (.inr (by decide : 128 ≤ lengthCell))).trans (count.trans len.symm),?_,?_,bitsKept⟩
    · change NativeNumericFormation.wordsAt _ sn (buffer a.widths (namedRows b.newTable b.newRows))
      intro i hi
      have ilt:=hi.trans_eq size
      rw [buf] at hi ⊢
      exact (congrArg BitVec.toNat (rowsKept i ilt)).trans (slab1 i hi)
    · intro r hr
      have hin : r.2 ∈ b.newIDs := by
        unfold RelayData.newIDs
        rw [← ids]
        exact List.mem_map_of_mem hr
      obtain ⟨val,hv,hbit⟩:=bitsKept r.2 (List.mem_append_right _ hin)
      have positive : 0 < w := start.2.2.2.2.2.2.2.2.2.2.2.1
      change ((run P ω v l).mem (W.side+r.2)).toNat =
        if ((visit W.planes NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos).cache r.2).getD false then 1 else 0
      rw [hbit,hv]
      cases val <;> simp [NativeLazyParseSide.word,Nat.mod_eq_of_lt (show 1 < 2^w by exact Nat.one_lt_two_pow positive.ne')]
