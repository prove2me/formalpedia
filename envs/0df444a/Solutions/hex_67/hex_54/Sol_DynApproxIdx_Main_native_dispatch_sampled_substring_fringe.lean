-- Prove2me | solution 1 for DynApproxIdx.Main.native_dispatch_sampled_substring_fringe
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:05:21.663515+00:00
-- url     : https://prove2.me/submissions/adb00e8c-71c2-4b28-9999-909ea74f5e0e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_41.hex_bc.Def_DynApproxIdx_Main_NativeHalfFringeDispatch
import Theorems.hex_ad.hex_f7.Thm_DynApproxIdx_Main_native_refresh_sampled_solo
import Theorems.hex_b0.hex_71.Thm_DynApproxIdx_Main_native_refresh_sampled_pair
import Theorems.hex_1e.hex_2e.Thm_DynApproxIdx_Main_native_branch_on_fringe_job_count
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeSubstringCompression NativeNumericFormation NativeNumericBatch
open NativeFringeLayerController NativeHalfFringeDispatch NativeJointFringePartition NativeRealizeArmPartition SubstringFringeView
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

private theorem tagLen (pc both : ℕ) :
    pc+(NativeFringeModeDispatch.code pc both).length=oneAt pc := by
  rw [NativeFringeModeDispatch.code,List.length_append,blen]
  rfl
private theorem soloLen (pc : ℕ) :
    oneAt pc+(NativeRefreshSampledSolo.program (oneAt pc) .pairs).length=oneEnd pc := by
  rw [NativeRefreshSampledSolo.program,List.length_append,List.length_append,blen,blen,NativeSampledFringeArm.program,List.length_append,blen]
  have pre:=prepLength (oneAt pc)
  unfold oneEnd NativeRefreshSampledSolo.refreshAt NativeRefreshSampledSolo.publishAt
  rw [←pre]
  omega

theorem solution : NativeHalfFringeDispatch.Spec := by
  intro σ w pc C work P ω c arg here entry
  let f0:=work.first
  obtain ⟨mode,wordFit,tagWidth,soloWidth,pairWidth,publishWidth,refreshWidth,outLow,outFit,r20,tag,hasSpace,hc,wbLo,heap,wbCap,wh,before,args⟩:=arg
  have rest:=afterAt (A:=NativeFringeModeDispatch.code pc (bothAt pc))
    (B:=NativeRefreshSampledSolo.program (oneAt pc) .pairs ++ ([(Instr.jmp (endAt pc))] ++ NativeRefreshSampledPair.program (bothAt pc) .pairs)) here
  rw [tagLen] at rest
  have hop:=afterAt (A:=NativeRefreshSampledSolo.program (oneAt pc) .pairs)
    (B:=[(Instr.jmp (endAt pc))] ++ NativeRefreshSampledPair.program (bothAt pc) .pairs) rest
  rw [soloLen] at hop
  have jumpAt : P[oneEnd pc]?=some (.jmp (endAt pc)) := by simpa using hop 0 (by simp)
  have bothCode:=afterAt (A:=[(Instr.jmp (endAt pc))]) (B:=NativeRefreshSampledPair.program (bothAt pc) .pairs) hop
  change At P (bothAt pc) _ at bothCode
  have tags : (Work.tag work)=1 ∨ (Work.tag work)=2 := by
    cases work
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨n,nt,point,reg,ui,uo,mframe,open1,peak1⟩:=
    native_branch_on_fringe_job_count σ w pc (bothAt pc) C.out (Work.tag work) P ω c wordFit tagWidth outLow outFit tags r20 tag (leftAt here) entry
  let u:=run P ω c n
  have coin : u.coinPos=c.coinPos := (peak1 n le_rfl).1
  have argsU := args u reg mframe
  have untouched (i : ℕ) (h:128 ≤ i) : u.mem i=c.mem i :=
    mframe _ (.inr h) (by simp [NativeFringeModeDispatch.changed];omega)
  have p23 : u.mem 23=c.mem 23 := mframe _ (.inl (by decide)) (by decide)
  have p63 : u.mem 63=c.mem 63 := mframe _ (.inl (by decide)) (by decide)
  have prog1 : Progress P ω c n 0 := by
    refine ⟨open1,?_⟩
    intro j hj
    simpa using (peak1 j hj).2
  cases work with
  | one a =>
    change a.job.mode=.pairs at mode
    let b:=chosenArm a C.planes C.perm C.temp ω c.coinPos
    let v:View:=⟨b.target,0,0,[]⟩
    change NativeRunSampledFringe.Args σ w C.N C.base C.top a C.planes C.perm C.temp u at argsU
    have hdrMin : 128 ≤ a.header := by
      have r:=argsU.ready
      obtain ⟨_,_,_,_,_,_,_,_,tl,hl,_,_,_,_,heap,space,_⟩:=r
      omega
    have oldHeader : (u.mem a.header).toNat=C.wb := (congrArg BitVec.toNat (untouched _ hdrMin)).trans wh
    have widthsU : NativePatchRelay.widthPlane C.wb (observe u).mem a.vocab :=
      fun i x h=>(congrArg BitVec.toNat (untouched _ (by omega))).trans (before i x h)
    have atSolo : At P (oneAt pc) (NativeRefreshSampledSolo.program (oneAt pc) a.job.mode) := by rw [mode];exact leftAt rest
    have pointU : u.pc=oneAt pc := point
    intro fits
    have fit0 : ∀x∈(chosenArm a C.planes C.perm C.temp ω c.coinPos).target,x.spell.length < cap σ := by
      simpa [compiledView] using fits
    have actualFit : ∀x∈(chosenArm a C.planes C.perm C.temp ω u.coinPos).target,x.spell.length < cap σ := by
      simpa only [coin] using fit0
    obtain ⟨m,words,g,L,t,l,r,mt,wt,finish,link,out,widths,ln,coins,per,tmp,new60,log,q23,q63,di,doo,frame,open2,peak2⟩:=
      native_refresh_sampled_solo σ w C.N C.base C.top (oneAt pc) C.wb a C.planes C.perm C.temp P ω u argsU publishWidth refreshWidth
        hasSpace hc wbLo heap wbCap oldHeader widthsU atSolo pointU actualFit
    rw [mode] at finish
    rw [coin] at out coins tmp new60 log frame
    let q:=run P ω u m
    let d:Config w:={q with pc:=endAt pc}
    have qpc : q.pc=oneEnd pc := finish
    have instruction : P[q.pc]?=some (.jmp (endAt pc)) := by rw [qpc];exact jumpAt
    have jump : DynBrooks.step P ω q=d := by rw [DynBrooks.step,instruction]
    have reach : run P ω c (n+m+1)=d := by
      rw [show (n+m+1)=1+(n+m) by omega,run,Function.iterate_add_apply]
      change DynBrooks.step P ω (run P ω c (n+m))=d
      rw [splitTime];exact jump
    have prog2 : Progress P ω u m (7*a.job.n) := ⟨open2,peak2⟩
    have jr : ¬IsCompleted P q := by
      rintro ⟨⟨i,hi⟩,_⟩
      rw [instruction] at hi
      cases hi
    have sizeBound : n+m+1 ≤ 2*(NativeFringeModeDispatch.load.emit.size+2)+3+bodyCost (.one a) v := by
      change n ≤ 2*(NativeFringeModeDispatch.load.emit.size+2)+3 at nt
      have mcap : m ≤ NativeRunSampledFringe.bound a+3*(onlyLeft.emit.size+2)+(NativeRefreshJournaledFringes.program.emit.size+2)*(3*v.fringe+9) := by simpa only [coin] using mt
      simp only [bodyCost];omega
    refine ⟨n+m+1,words,g,L,t,l,r,sizeBound,wt,?_⟩
    dsimp only [compiledView]
    rw [reach]
    refine ⟨rfl,link,out,widths,ln,coins,per,tmp,new60,log,q23.trans p23,q63.trans p63,di.trans ui,doo.trans uo,?_,?_,?_⟩
    · intro i low H K J S G no W
      exact (frame i low H K J S G no W).trans (untouched i low)
    · intro j hj
      by_cases last : j=n+m
      · rw [last,splitTime];exact jr
      exact (join P ω c n m 0 (7*a.job.n) prog1 prog2).1 _ (by omega)
    · intro j hj
      have peak := (join P ω c n m 0 (7*a.job.n) prog1 prog2).2
      have h : (↑(n+m):ℕ∞) ≤ ↑(n+m+1) := by exact_mod_cast (show n+m ≤ n+m+1 by omega)
      have bound : usedCells c+↑(n+m)+↑(0+7*a.job.n) ≤ usedCells c+↑(n+m+1)+↑(7*a.job.n) := by simp only [Nat.zero_add];exact add_le_add (add_le_add le_rfl h) le_rfl
      by_cases endJ : j≤n+m
      · exact (peak _ endJ).trans bound
      have eq : j=n+m+1 := by omega
      rw [eq,reach]
      change usedCells q ≤ _
      have prev := peak (n+m) le_rfl
      rw [splitTime P ω c n m] at prev
      exact prev.trans bound
  | two a =>
    change a.left.job.mode=.pairs at mode
    let b:=Joint a C.planes C.perm C.temp ω c.coinPos
    let v:View:=⟨b.left.target,C.x,C.y,b.right.target⟩
    change NativePrepareBothFringeSides.Args σ w C.N C.base C.top a C.planes C.perm C.temp u at argsU
    have hdrMin : 128 ≤ a.left.header := by
      have r:=argsU.leftReady
      obtain ⟨_,_,_,_,_,_,_,_,tl,hl,_,_,_,_,heap,space,_⟩:=r
      omega
    have oldHeader : (u.mem a.left.header).toNat=C.wb := (congrArg BitVec.toNat (untouched _ hdrMin)).trans wh
    have widthsU : NativePatchRelay.widthPlane C.wb (observe u).mem a.left.vocab :=
      fun i x h=>(congrArg BitVec.toNat (untouched _ (by omega))).trans (before i x h)
    have pairsWide : 8*((NativeExecuteJournaledPair.program a.left.job.mode).degree+1)*Nat.clog 2 (σ+3) ≤ w := by
      rw [mode];exact pairWidth
    have atBoth : At P (bothAt pc) (NativeRefreshSampledPair.program (bothAt pc) a.left.job.mode) := by rw [mode];exact bothCode
    have pointU : u.pc=bothAt pc := point
    intro fits
    have actualFit : ∀z∈(Joint a C.planes C.perm C.temp ω u.coinPos).left.target++(Joint a C.planes C.perm C.temp ω u.coinPos).right.target,z.spell.length < cap σ := by
      rw [coin]
      exact fits
    obtain ⟨m,words,g,L,t,l,r,mt,wt,finish,link,out,widths,ln,coins,per,tmp,new60,log,q23,q63,di,doo,frame,open2,peak2⟩:=
      native_refresh_sampled_pair σ w C.N C.base C.top (bothAt pc) C.wb C.x C.y a C.planes C.perm C.temp P ω u argsU pairsWide refreshWidth
        hasSpace hc wbLo heap wbCap oldHeader widthsU atBoth pointU actualFit
    rw [mode] at finish
    rw [coin] at out coins tmp new60 log frame
    have prog2 : Progress P ω u m (7*a.n) := ⟨open2,peak2⟩
    have full := join P ω c n m 0 (7*a.n) prog1 prog2
    have sizeBound : n+m ≤ 2*(NativeFringeModeDispatch.load.emit.size+2)+3+bodyCost (.two a) v := by
      have mcap : m ≤ NativeRunSampledFringePair.bound a+(NativeRefreshJournaledFringes.program.emit.size+2)*(3*v.fringe+9) := by simpa only [coin] using mt
      simp only [bodyCost];omega
    refine ⟨n+m,words,g,L,t,l,r,sizeBound,wt,?_⟩
    dsimp only [compiledView]
    rw [splitTime P ω c n m]
    refine ⟨finish,link,out,widths,ln,coins,per,tmp,new60,log,q23.trans p23,q63.trans p63,di.trans ui,doo.trans uo,?_,full.1,by simpa [Work.total] using full.2⟩
    intro i low H K J S G no W
    exact (frame i low H K J S G no W).trans (untouched i low)
