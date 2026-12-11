-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_edit_layer_with_dictionary_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T12:42:01.123682+00:00
-- url     : https://prove2.me/submissions/f3aed6bb-895b-4264-a6c5-23a69e84bbc8

import Definitions.hex_d1.hex_60.Def_DynApproxIdx_Main_NativeExecuteEditLayerOrigin
import Theorems.hex_32.hex_f9.Thm_DynApproxIdx_Main_native_advance_edit_patch_header
import Theorems.hex_d5.hex_e5.Thm_DynApproxIdx_Main_native_emit_parent_parse_patch_with_origin
import Theorems.hex_de.hex_5c.Thm_DynApproxIdx_Main_native_finish_edit_patch_framed
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair NativePatchWindowLoad
open NativePermanentSideArguments NativeAdvanceEditPatchHeader NativeFinishEditPatch NativeExecuteEditLayer
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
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

theorem solution : NativeExecuteEditLayerOrigin.Spec := by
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
  obtain ⟨m,wo,wn,so,sn,ro,rn,L',L'',mt,wt0,wt1,pc1,p0,p1,midModel,finalModel,placed,recordFloor,provenance,rank,cursor,tree,as0,ac0,as1,ac1,slab0,slab1,spell0,spell1,widths0,widths1,
    fullFrame,vi,vo,op1,pk1⟩:=native_emit_parent_parse_patch_with_origin σ w (parentAt pc) p.radix p.root p.op a.arena a.table a.pass a.layers a.top a.U a.row a.original a.old
      p.decode p.name a.cut p.oldMiddle p.newMiddle p.left.limit p.right.limit p.before p.after p.beforeTokens p.afterTokens a.widths a.sides p.dictionary p.vocabulary P ω u
      capEq prepare origin prepWide emitWide emitReady (leftAt rest) point
  let v:=run P ω u m
  let b:=p.relay so sn L' L''
  let e:=p.update wo wn
  have emitted : Emitted p b wo wn rn u v :=
    ⟨wt0,wt1,p0,p1,midModel,finalModel,rank,cursor,tree,as0,ac0,as1,ac1,slab0,slab1,spell0,spell1,widths0,widths1,fullFrame,(pk1 m le_rfl).1⟩
  have dictionary : NativeExecuteEditLayerOrigin.PublishedDictionary σ p wo wn rn u v :=
    ⟨placed,recordFloor,provenance⟩
  obtain ⟨start,next,fit,safe,rwide,rready⟩:=finish so sn wo wn rn L' L'' u v frame0 emitted dictionary
  have tail:=afterAt (A:=NativeEmitParentPatch.code (parentAt pc) p.op)
    (B:=NativeFinishEditPatch.code (relayAt pc p.op) (NativeParseInfo.kind p.op)) rest
  rw [parentLength] at tail
  have readyCode : At P (relayAt pc p.op) (NativeFinishEditPatch.code (relayAt pc p.op) e.mode) := by
    have same : e.mode=NativeParseInfo.kind p.op := mode
    rw [same];exact tail
  obtain ⟨l,words,g,beforeCommit,commitOut,done,lt,wordsCap,pc2,coins,cache',output,fr,related,pass,heap,dir,depth,cut,rem,array,count,controls,rows,ob,nb,wb,di,doo,alive,space⟩:=
    native_finish_edit_patch_framed σ w N base (relayAt pc p.op) e b W cache P ω v capEq start next fit safe rwide rready readyCode pc1
  have oldCoin : v.coinPos=c.coinPos := (pk1 m le_rfl).1.trans (peak n le_rfl).1
  rw [oldCoin] at coins cache' ob nb fr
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
  refine ⟨n+(m+l),wo,wn,words,rn,so,sn,L',L'',u,v,g,beforeCommit,commitOut,done,⟨time,wordsCap,emitted,?_⟩,⟨frame0,fr⟩,dictionary⟩
  dsimp only
  rw [splitTime P ω c n (m+l),splitTime P ω u m l]
  exact ⟨end_,coins,cache',output,related,pass,heap,dir,depth,cut,rem,array,count,controls,rows,ob,nb,wb,
    di.trans (vi.trans (link.input.trans zi)),doo.trans (vo.trans (link.output.trans zo)),prog.1,by simpa using prog.2⟩
