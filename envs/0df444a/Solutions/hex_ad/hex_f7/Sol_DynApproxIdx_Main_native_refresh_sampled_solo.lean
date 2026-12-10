-- Prove2me | solution 1 for DynApproxIdx.Main.native_refresh_sampled_solo
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:04:18.847279+00:00
-- url     : https://prove2.me/submissions/fcd90713-5e37-4dc4-8ad2-8b3938751883
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_37.hex_c5.Def_DynApproxIdx_Main_NativeRefreshSampledSolo
import Theorems.hex_a2.hex_61.Thm_DynApproxIdx_Main_native_run_sampled_substring_fringe_frame
import Theorems.hex_9d.hex_22.Thm_DynApproxIdx_Main_native_realize_partition_from_tape
import Theorems.hex_f6.hex_f7.Thm_DynApproxIdx_Main_native_publish_sampled_solo_fringe
import Theorems.hex_ce.hex_bd.Thm_DynApproxIdx_Main_native_refresh_fringe_widths_preserving_journal
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringCompression NativeNumericFormation NativeNumericBatch NativeFringeLayerController NativeFringeSlabPlacement
open NativeReadyPartitionInvocation NativeRealizeArmPartition NativeRefreshSampledSolo NumericParsePass SubstringFringeView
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
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
private theorem prepLength (pc : ℕ) :
    pc+(NativePrepareSerializedSidePlan.code pc).length=NativePrepareSerializedSidePlan.endAt pc := by
  let a:=NativePartitionArmArguments.program.emit.size
  let b:=NativeSideRequestInput.program.emit.size
  let c:=NativePreparePartitionPlane.cursors.emit.size
  let d:=TemporarySideJournal.route.emit.size
  let e:=NativeMaterializedQuerySide.save.emit.size
  let f:=NativeReadSideBatch.advance.emit.size
  rw [NativePrepareSerializedSidePlan.code,List.length_append,blen,NativePreparePartitionPlane.code,List.length_append,blen,List.length_append,blen,
    NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,NativeMaterializedQuerySide.code,List.length_append,blen,
    TemporarySideJournal.lookupCode,List.length_append,blen]
  change pc+(a+(b+(c+(4+(d+12+e)+f+1))))=pc+a+b+c+4+d+12+e+f+1
  omega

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

theorem solution : NativeRefreshSampledSolo.Spec := by
  intro σ w N base top pc wb a p perm temp P ω c arg onlyWide widthWide hcache hc wbLo heap widths oldHeader before here entry
  dsimp only
  intro fit
  let b:=chosenArm a p perm temp ω c.coinPos
  let v:View:=⟨b.target,0,0,[]⟩
  let trace:=visit p perm ω (a.job.plan.items.map Prod.fst) temp c.coinPos
  have ⟨modelReady,_,_⟩:=native_realize_partition_from_tape (cap σ) w N top a p perm temp ω c arg.separate arg.ready
  have old := arg.ready
  obtain ⟨good,safe,bf,big,cnt,pl,raw,ncap,tl,hl,hh,il,ic,sep,memHeap,scratch,ramCap,r62,r63,_⟩:=old
  have gl:=arg.cacheLayout
  obtain ⟨floor,ps,pf,qs,qf,bc⟩:=gl
  have topLow:=arg.topFloor
  have splitHere:=afterAt (A:=NativeSampledFringeArm.program pc a.job.mode)
    (B:=onlyLeft.emit.code (publishAt pc a.job.mode) ++ NativeRefreshJournaledFringes.program.emit.code (refreshAt pc a.job.mode)) here
  have len : pc+(NativeSampledFringeArm.program pc a.job.mode).length=publishAt pc a.job.mode := by
    rw [NativeSampledFringeArm.program,List.length_append,blen,←Nat.add_assoc,prepLength]
    rfl
  rw [len] at splitHere
  have widthHere:=afterAt (A:=onlyLeft.emit.code (publishAt pc a.job.mode))
    (B:=NativeRefreshJournaledFringes.program.emit.code (refreshAt pc a.job.mode)) splitHere
  rw [blen] at widthHere
  change At P (refreshAt pc a.job.mode) _ at widthHere
  obtain ⟨n,words,L,ghost,nt,wt,point,link,out,coins,per,tmp,new60,log,zi,zo,p23,p63,frame,active,peak⟩:=
    native_run_sampled_substring_fringe_frame σ w N base top pc a p perm temp P ω c arg (leftAt here) entry
  let u:=run P ω c n
  let l:=slab b (ghost.mem 61)
  let r:=blank (ghost.mem 61)
  let t:=(pack b.job.t b.job.rows).2
  have logLow (i : ℕ) (h:i∈trace.log) : p.querySide ≤ i := by
    obtain ⟨j,hj,atJ⟩:=(native_compose_query_side_visits w p perm temp ω c.coinPos (a.job.plan.items.map Prod.fst)).2.2.2.2 i h
    rcases atJ with rfl|rfl <;> omega
  have lcount (i : ℕ) (h:i∈a.job.plan.items.map Prod.fst) : i<N := by
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp h;exact (arg.ids _ hz).1
  have sideCap:=arg.planeCap
  have gHeader : ghost.mem b.header=wb := by
    have low:128 ≤ a.header := by omega
    have equal : u.mem a.header=c.mem a.header :=
      frame _ low (.inr (by omega)) (.inr hl) (.inl (by omega))
        (fun j hj=>by have :=lcount j hj;omega) (.inl (by omega)) (fun h=>by have :=logLow _ h;omega)
    exact (link.mem _ (.inr low)).symm.trans ((congrArg BitVec.toNat equal).trans oldHeader)
  have old63 : (c.mem 63).toNat=b.header := by
    change (hypothetical a (observe c)).mem 63=a.header at r63
    have low : 128 ≤ a.job.plan.sideBase := good.2.2.1
    simpa [b,chosenArm,replace,hypothetical,observe,show ¬a.job.plan.sideBase ≤ 63 by omega] using r63
  have coord63 : ghost.mem 63=b.header :=
    (link.mem 63 (.inl (by decide))).symm.trans ((congrArg BitVec.toNat p63).trans old63)
  have widthOld : NativePatchRelay.widthPlane wb ghost.mem b.vocab := by
    intro i symbol h
    change a.vocab[i]?=some symbol at h
    have ib : i<a.vocab.length := (List.getElem?_eq_some_iff.mp h).choose
    have same : u.mem (wb+i)=c.mem (wb+i) :=
      frame _ (by omega) (.inr (by omega)) (.inl (by omega)) (.inl (by omega))
        (fun j _=>by omega) (.inl (by omega)) (fun h=>by have :=logLow _ h;omega)
    exact (link.mem _ (.inr (by omega))).symm.trans ((congrArg BitVec.toNat same).trans (before i symbol h))
  have topFit : b.job.top+words ≤ b.header := by change a.job.top+words ≤ a.header;omega
  obtain ⟨z,normalize,outZ,lbox,rbox,ln,zi2,zo2,norm⟩:=native_publish_sampled_solo_fringe.1 (cap σ) words b _ ghost L modelReady
    topFit hc coord63 out
  obtain ⟨m,mt,point2,link2,active2,peak2⟩:=
    native_command_link onlyLeft native_publish_sampled_solo_fringe.2 σ w onlyWide ghost z 3 normalize P ω (publishAt pc a.job.mode) u point
      (leftAt splitHere) link
  let q:=run P ω u m
  have keepQ (i : ℕ) (rg:Outside 64 i) (x8:i≠b.header+8) (x9:i≠b.header+9) (x10:i≠b.header+10) : q.mem i=u.mem i :=
    BitVec.eq_of_toNat_eq ((link2.mem i rg).trans ((norm i x8 x9 x10).trans (link.mem i rg).symm))
  have widthZ : NativePatchRelay.widthPlane wb z.mem b.vocab := by
    intro i sym h
    have ib : i<a.vocab.length := (List.getElem?_eq_some_iff.mp h).choose
    have he : b.header=a.header := rfl
    exact (norm _ (by omega) (by omega) (by omega)).trans (widthOld i sym h)
  have small : wb+L.length<cap σ := by change L.length ≤ a.vocab.length+a.job.n at ln;omega
  have atHead : 128 ≤ b.header := by change 128 ≤ a.header;omega
  have widthsEnd : wb+L.length ≤ b.header := by
    change wb+L.length ≤ a.header
    change L.length ≤ a.vocab.length+a.job.n at ln
    omega
  have fitSlab (s : Slab) (h:Within b s) : NativeRefreshFringeWidths.fits (cap σ) wb L.length s := by
    obtain ⟨lo,hi⟩:=h
    change a.job.plan.dst ≤ s.start at lo
    change s.start+6*s.rows.length ≤ a.job.last at hi
    exact ⟨by omega,by omega,.inr (by change L.length ≤ a.vocab.length+a.job.n at ln;omega)⟩
  have logLen : trace.log.length ≤ 2*a.job.n := by
    simpa only [trace,List.length_map,NativeSubstringCompression.Job.n] using
      (native_compose_query_side_visits w p perm temp ω c.coinPos (a.job.plan.items.map Prod.fst)).2.2.2.1
  have journalCap : top+trace.log.length<cap σ := by have :=arg.topCap;omega
  have logAtGhost : z.mem 60=top+trace.log.length :=
    (norm _ (by omega) (by omega) (by omega)).trans ((link.mem 60 (.inl (by decide))).symm.trans new60)
  obtain ⟨k,g,kt,finalPC,newMatch,newOutputs,newWidth,di,doo,after60,frame',unfinished,size⟩:=
    native_refresh_fringe_widths_preserving_journal σ w wb b.job.top words (refreshAt pc a.job.mode) (top+trace.log.length) b v z L t l r P ω q outZ widthZ
      wbLo small atHead hc (by change a.job.top+words ≤ wb;omega) widthsEnd (fitSlab _ lbox) (fitSlab _ rbox)
      logAtGhost journalCap ((norm 63 (by omega) (by omega) (by omega)).trans coord63) ((norm b.header (by omega) (by omega) (by omega)).trans gHeader)
      (by simpa [v] using fit) widthWide widthHere point2 link2
  let d:=run P ω q k
  have stable (i : ℕ) (hi:Outside 64 i) (ext:i < wb ∨ wb+L.length ≤ i) (reg:i∉NativeRefreshJournaledFringes.changed)
      (x8:i≠b.header+8) (x9:i≠b.header+9) (x10:i≠b.header+10) : d.mem i=u.mem i :=
    (frame' i hi reg ext).trans (keepQ i hi x8 x9 x10)
  have keep (i : ℕ) (h:p.persistentSide ≤ i) : d.mem i=u.mem i := by
    have bHead:b.header+11 ≤ p.persistentSide := hcache
    exact stable i (.inr (by omega)) (.inr (by omega)) (by simp [NativeRefreshJournaledFringes.changed,NativeRefreshFringeWidths.touched];omega) (by omega) (by omega) (by omega)
  have retain (f1 f2 : ℕ) (lo1:p.persistentSide ≤ f1) (lo2:p.persistentSide ≤ f2) (known : Cache) (old:cached u.mem f1 f2 N known) : cached d.mem f1 f2 N known := by
    intro i hi
    exact copyCell _ (keep _ (by omega)) (keep _ (by omega)) (old i hi)
  have finalLog : logAt top trace.log (observe d).mem := by
    intro i hi
    exact (congrArg BitVec.toNat (keep _ (by omega))).trans (log i hi)
  have total : run P ω c (n+m+k)=d := by rw [splitTime P ω c (n+m) k,splitTime P ω c n m]
  have pg1 : Progress P ω c n (7*a.job.n) := ⟨active,peak⟩
  have pg2 : Progress P ω u m 0 := by
    refine ⟨fun j h=>(active2 _ h).2.2,?_⟩
    intro j h
    have cast : (↑j:ℕ∞) ≤ ↑m := by exact_mod_cast h
    simpa using ((peak2 _ h).2.trans (add_le_add le_rfl cast))
  have pg3 : Progress P ω q k 0 := by
    refine ⟨unfinished,?_⟩
    intro j h
    have cast : (↑j:ℕ∞) ≤ ↑k := by exact_mod_cast h
    simpa using ((size _ h).2.trans (add_le_add le_rfl cast))
  have full := join P ω c (n+m) k _ _ (join P ω c n m _ _ pg1 pg2) (by rwa [splitTime])
  refine ⟨n+m+k,words,g,L,t,l,r,?_,wt,?_⟩
  · have mBound : m ≤ 3*(onlyLeft.emit.size+2) := by simpa only [Nat.mul_comm] using mt
    exact Nat.add_le_add (Nat.add_le_add nt mBound) kt
  rw [total]
  refine ⟨finalPC,newMatch,newOutputs,newWidth,ln,(size k le_rfl).1.trans ((peak2 m le_rfl).1.trans coins),
    retain _ _ le_rfl (by omega) _ per,retain _ _ (by omega) (by omega) _ tmp,
    after60,finalLog,
    (stable 23 (.inl (by decide)) (.inl (by omega)) (by decide) (by omega) (by omega) (by omega)).trans p23,
    (stable 63 (.inl (by decide)) (.inl (by omega)) (by decide) (by omega) (by omega) (by omega)).trans p63,
    di.trans (link2.input.trans (zi2.trans (link.input.symm.trans zi))),doo.trans (link2.output.trans (zo2.trans (link.output.symm.trans zo))),?_,full.1,by simpa using full.2⟩
  intro i low hg wg hdr no lg addr wg'
  change i < b.header+3 ∨ b.header+11 ≤ i at hdr
  exact (stable i (.inr low) wg' (by simp [NativeRefreshJournaledFringes.changed,NativeRefreshFringeWidths.touched];omega) (by omega) (by omega) (by omega)).trans
    (frame i low hg wg hdr no lg addr)
