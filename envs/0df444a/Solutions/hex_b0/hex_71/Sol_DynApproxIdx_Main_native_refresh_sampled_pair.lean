-- Prove2me | solution 1 for DynApproxIdx.Main.native_refresh_sampled_pair
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:03:15.63132+00:00
-- url     : https://prove2.me/submissions/b21d3ca9-ac56-4c5c-b746-61b0e58faecb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_48.hex_e3.Def_DynApproxIdx_Main_NativeRefreshSampledPair
import Theorems.hex_84.hex_9b.Thm_DynApproxIdx_Main_native_run_sampled_substring_fringe_pair_frame
import Theorems.hex_1c.hex_84.Thm_DynApproxIdx_Main_native_pair_output_from_models
import Theorems.hex_ce.hex_bd.Thm_DynApproxIdx_Main_native_refresh_fringe_widths_preserving_journal
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeJointFringePartition NativePrepareBothFringeSides NativeRefreshSampledPair
open NativeSubstringCompression NativeNumericFormation NativeNumericBatch NativeFringeLayerController NativeFringeSlabPlacement NumericParsePass
open NativeReadyPartitionInvocation NativeRealizeArmPartition SubstringFringeView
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

private theorem beforePairLength (pc : ℕ) :
    pc+(NativePrepareBothFringeSides.code pc).length=NativePrepareBothFringeSides.endAt pc := by
  rw [NativePrepareBothFringeSides.code,List.length_append,List.length_append,List.length_append,blen,blen]
  have first:=prepLength pc
  have second:=prepLength (NativePrepareBothFringeSides.rightAt pc)
  unfold NativePrepareBothFringeSides.endAt NativePrepareBothFringeSides.backAt
  rw [←second]
  unfold NativePrepareBothFringeSides.rightAt NativePrepareBothFringeSides.moveAt
  rw [←first]
  omega

theorem solution : NativeRefreshSampledPair.Spec := by
  intro σ w N base top pc wb x y a p perm temp P ω c arg wide widthWide hcache hc wbLo heap widths oldHeader before here entry
  dsimp only
  intro fit
  let b:=Joint a p perm temp ω c.coinPos
  let v:View:=⟨b.left.target,x,y,b.right.target⟩
  let trace:=visit p perm ω (ids a.left++ids a.right) temp c.coinPos
  let f:=b.left
  have lay : b.layout (cap σ) := arg.joint
  have old := arg.leftReady
  obtain ⟨good,safe,bf,big,cnt,pl,raw,ncap,tl,hl,hh,il,ic,sep,memHeap,scratch,ramLimit,r62,r63,rec,pub,lp,rp,la,rb,lr,rr,le,re,lbuf,rbuf,planes,model,_⟩:=old
  have oldR:=arg.rightReady
  obtain ⟨_,_,_,_,_,pr,_⟩:=oldR
  have capLog:=arg.topCap
  have topLow:=arg.topFloor
  have gl:=arg.heaps
  obtain ⟨floor,ps,pf,qs,qf,bc⟩:=gl
  have leftBounds:=arg.leftBounds
  obtain ⟨separate,idsL,_,planeCap,packetCap,_⟩:=leftBounds
  have rightBounds:=arg.rightBounds
  obtain ⟨_,idsR,_,_,_,_⟩:=rightBounds
  have together := lay
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=together
  obtain ⟨n,wl,wr,start,middle,ghost,L,L',nt,wt,point,link,Lout,pos,same,second,p9,p10,buf,coins,per,tmp,new60,
    log,zi,zo,p23,p63,frame,active,peak⟩:=
    native_run_sampled_substring_fringe_pair_frame σ w N base top pc a p perm temp P ω c arg wide hcache (leftAt here) entry
  let u:=run P ω c n
  let next:=NativeSubstringJobPair.advance b.right (pack f.job.t f.job.rows).2 L (f.job.top+wl) start
  let l:=slab f start
  let r:=slab next (ghost.mem 61)
  let t:=(pack next.job.t next.job.rows).2
  have complete : Outputs f f.job.top (wl+wr) (cap σ) v ghost L' t l r ∧ Within f l ∧ Within f r ∧ L'.length≤f.vocab.length+b.n :=
    native_pair_output_from_models (cap σ) wl wr start x y b middle ghost L L' lay model
      (fun z hz=>(pl _ hz).1) (fun z hz=>(pr _ hz).1) Lout pos second p9 p10 buf
  obtain ⟨outs,lbox,rbox,ln⟩:=complete
  change f.job.top+wordCharge b.N*b.n ≤ wb at heap
  change wb+f.vocab.length+b.n ≤ f.job.plan.sideBase at widths
  change wl+wr ≤ wordCharge b.N*b.n at wt
  change f.header+11 ≤ p.persistentSide at hcache
  change f.header+11<cap σ at hc
  change 128 ≤ f.job.top at tl
  change f.job.last≤f.header at hl
  change f.job.plan.dst+9*f.job.n≤f.job.last at scratch
  change f.job.plan.sideBase+N ≤ f.job.plan.dst at planeCap
  change ∀i,128 ≤ i → (i < f.job.top ∨ f.job.top+(wl+wr) ≤ i) →
    (i < f.job.plan.dst ∨ f.job.last ≤ i) → (i < f.header+3 ∨ f.header+11 ≤ i) →
    (∀j∈ids a.left++ids a.right,i≠f.job.plan.sideBase+j) → (i < top ∨ top+trace.log.length ≤ i) →
    i∉trace.log → u.mem i=c.mem i at frame
  have fab : f.header=a.left.header := rfl
  change f.job.last < cap σ at ramLimit
  have lcount (i : ℕ) (h:i∈ids a.left++ids a.right) : i<N := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h;exact idsL _ hb
    · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h;exact idsR _ hb
  have logLow (i : ℕ) (h:i∈trace.log) : p.querySide ≤ i := by
    obtain ⟨j,hj,atJ⟩:=(native_compose_query_side_visits w p perm temp ω c.coinPos (ids a.left++ids a.right)).2.2.2.2 i h
    rcases atJ with rfl|rfl <;> omega
  have gHeader : ghost.mem f.header=wb := by
    have low:128 ≤ f.header := by omega
    have equal : u.mem f.header=c.mem f.header :=
      frame _ low (.inr (by omega)) (.inr hl) (.inl (by omega))
        (fun j hj=>by have :=lcount j hj;omega) (.inl (by omega)) (fun h=>by have :=logLow _ h;omega)
    exact (link.mem _ (.inr low)).symm.trans ((congrArg BitVec.toNat equal).trans oldHeader)
  have old63 : (c.mem 63).toNat=f.header := by
    change (c.mem 63).toNat=a.left.header
    change (hypothetical a.left (observe c)).mem 63=a.left.header at r63
    have low : 128 ≤ a.left.job.plan.sideBase := good.2.2.1
    simpa [f,b,Joint,replace,hypothetical,observe,show ¬a.left.job.plan.sideBase ≤ 63 by omega] using r63
  have coord63 : ghost.mem 63=f.header :=
    (link.mem 63 (.inl (by decide))).symm.trans ((congrArg BitVec.toNat p63).trans old63)
  have widths' : NativePatchRelay.widthPlane wb ghost.mem f.vocab := by
    intro i symbol h
    have ib : i<f.vocab.length := (List.getElem?_eq_some_iff.mp h).choose
    have same : u.mem (wb+i)=c.mem (wb+i) :=
      frame _ (by omega) (.inr (by omega)) (.inl (by omega)) (.inl (by omega))
        (fun j _=>by omega) (.inl (by omega)) (fun h=>by have :=logLow _ h;omega)
    exact (link.mem _ (.inr (by omega))).symm.trans ((congrArg BitVec.toNat same).trans (before i symbol h))
  have small : wb+L'.length<cap σ := by omega
  have atHead : 128 ≤ f.header := by omega
  have widthsEnd : wb+L'.length≤f.header := by omega
  have fitSlab (s : Slab) (h:Within f s) : NativeRefreshFringeWidths.fits (cap σ) wb L'.length s := by
    obtain ⟨lo,hi⟩:=h
    exact ⟨by omega,by omega,.inr (by omega)⟩
  have restCode:=afterAt (A:=NativeRunSampledFringePair.program pc a.left.job.mode)
    (B:=NativeRefreshJournaledFringes.program.emit.code (refreshAt pc a.left.job.mode)) here
  have len : pc+(NativeRunSampledFringePair.program pc a.left.job.mode).length=refreshAt pc a.left.job.mode := by
    rw [NativeRunSampledFringePair.program,List.length_append,blen,←Nat.add_assoc,beforePairLength]
    rfl
  rw [len] at restCode
  have logLen : trace.log.length ≤ 2*(a.left.job.n+a.right.job.n) := by
    simpa only [trace,ids,List.length_append,List.length_map,NativeSubstringCompression.Job.n] using
      (native_compose_query_side_visits w p perm temp ω c.coinPos (ids a.left++ids a.right)).2.2.2.1
  have journalCap : top+trace.log.length<cap σ := by have :=arg.topCap;omega
  have logAtGhost : ghost.mem 60=top+trace.log.length := (link.mem 60 (.inl (by decide))).symm.trans new60
  obtain ⟨k,g,kt,finalPC,newMatch,newOutputs,newWidth,di,doo,after60,frame',unfinished,size⟩:=
    native_refresh_fringe_widths_preserving_journal σ w wb f.job.top (wl+wr) (refreshAt pc a.left.job.mode) (top+trace.log.length) f v ghost L' t l r P ω u outs widths'
      wbLo small atHead hc (by omega) widthsEnd (fitSlab _ lbox) (fitSlab _ rbox) logAtGhost journalCap coord63 gHeader fit widthWide restCode point link
  let d:=run P ω u k
  have keep (i : ℕ) (h:p.persistentSide ≤ i) : d.mem i=u.mem i := by
    exact frame' i (.inr (by omega)) (by simp [NativeRefreshJournaledFringes.changed,NativeRefreshFringeWidths.touched];omega) (.inr (by omega))
  have retain (f1 f2 : ℕ) (lo1:p.persistentSide≤f1) (lo2:p.persistentSide≤f2) (known : Cache) (old:cached u.mem f1 f2 N known) : cached d.mem f1 f2 N known := by
    intro i hi
    exact copyCell _ (keep _ (by omega)) (keep _ (by omega)) (old i hi)
  have finalLog : logAt top trace.log (observe d).mem := by
    intro i hi
    exact (congrArg BitVec.toNat (keep _ (by omega))).trans (log i hi)
  have total : run P ω c (n+k)=d := splitTime P ω c n k
  refine ⟨n+k,wl+wr,g,L',t,l,r,Nat.add_le_add nt kt,wt,?_⟩
  rw [total]
  refine ⟨finalPC,newMatch,newOutputs,newWidth,ln,(size k le_rfl).1.trans coins,retain _ _ le_rfl (by omega) _ per,
    retain _ _ (by omega) (by omega) _ tmp,
    after60,finalLog,
    (frame' 23 (.inl (by decide)) (by decide) (.inl (by omega))).trans p23,
    (frame' 63 (.inl (by decide)) (by decide) (.inl (by omega))).trans p63,di.trans zi,doo.trans zo,?_,?_,?_⟩
  · intro i low hg wg hdr no lg addr wg'
    exact (frame' i (.inr low) (by simp [NativeRefreshJournaledFringes.changed,NativeRefreshFringeWidths.touched];omega) wg').trans
      (frame i low hg wg hdr no lg addr)
  · intro j hj
    by_cases small : j<n
    · exact active _ small
    have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq];exact unfinished _ (by omega)
  · intro j hj
    by_cases small : j≤n
    · have h : (↑n:ℕ∞) ≤ ↑(n+k) := by exact_mod_cast (show n≤n+k by omega)
      exact (peak _ small).trans (add_le_add (add_le_add le_rfl h) le_rfl)
    have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq]
    have lift : (↑(j-n):ℕ∞) ≤ ↑k := by exact_mod_cast (show j-n ≤ k by omega)
    calc
      _ ≤ usedCells u+↑(j-n) := (size _ (by omega)).2
      _ ≤ usedCells c+↑n+↑(7*a.n)+↑k := add_le_add (peak _ le_rfl) lift
      _ = _ := by push_cast;abel
