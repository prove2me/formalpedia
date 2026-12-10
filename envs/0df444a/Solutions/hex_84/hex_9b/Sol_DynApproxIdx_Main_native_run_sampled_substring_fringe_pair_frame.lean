-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_sampled_substring_fringe_pair_frame
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:01:02.047417+00:00
-- url     : https://prove2.me/submissions/ed30631a-026a-4320-9517-6bb7231f2442
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_33.hex_2c.Def_DynApproxIdx_Main_NativeSampledPairFrame
import Theorems.hex_f9.hex_5b.Thm_DynApproxIdx_Main_native_prepare_both_fringe_partitions_frame
import Theorems.hex_29.hex_4e.Thm_DynApproxIdx_Main_native_compress_both_with_preserved_query_journal
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeJointFringePartition NativePrepareBothFringeSides NativeRunSampledFringePair
open NativeSubstringCompression NativeNumericFormation NativeNumericBatch
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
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

private theorem quiet {i : ℕ} (ge:128 ≤ i) : i∉insert 62 NativeExecuteJournaledArm.touched := by
  unfold NativeExecuteJournaledArm.touched NativeSubstringArmExecution.changed NativeSubstringCompression.used
  unfold NativeInternedParsePass.registers
  open NativeInternedParsePass NativeNumericBatch NativeOrderedLookup SignatureArena in
    simp [loaderPairs,fillRegs,internRegs,spliceRegisters,splitRegisters,joinWorkRegs]
    omega

theorem solution : NativeRunSampledFringePair.FrameSpec := by
  intro σ w N base top pc a p perm temp P ω c arg wide space here entry
  let b:=Joint a p perm temp ω c.coinPos
  let v:=visit p perm ω (ids a.left++ids a.right) temp c.coinPos
  let finish:=NativeExecuteJournaledPair.program b.left.job.mode
  obtain ⟨n,nt,point,prepared,partition,coins,per,tmp,new60,log,ui,uo,preFrame,preRegs,active,peak⟩:=
    native_prepare_both_fringe_partitions_frame σ w N base top pc a p perm temp P ω c arg (leftAt here) entry
  let u:=run P ω c n
  have ch : b.ready (cap σ) (observe u) := prepared
  have layout:=ch.1
  have ready0:=ch.2.1
  obtain ⟨_,_,_,_,_,_,_,_,lo,hl,_,_,_,_,heap,_,_⟩:=ready0
  have current := arg.heaps
  obtain ⟨floor,ps,pf,qs,qf,bc⟩:=current
  have logs : v.log.length ≤ 2*(a.left.job.n+a.right.job.n) := by
    simpa only [v,List.length_append,ids,List.length_map,NativeSubstringCompression.Job.n] using
      (native_compose_query_side_visits w p perm temp ω c.coinPos (ids a.left++ids a.right)).2.2.2.1
  have tail : top+v.log.length<cap σ := by have :=arg.topCap;omega
  obtain ⟨k,wl,wr,start,middle,z,L,L',kt,wt,tr,first,whereStart,second,p9,p10,buf,cur,zi,zo,frame⟩:=
    native_compress_both_with_preserved_query_journal.1 (cap σ) (top+v.log.length) b (observe u) ch new60 tail
  have jointSpace := layout
  obtain ⟨_,_,_,_,_,_,_,_,dstCommon,_,_,_,reserved,_,_⟩:=jointSpace
  change b.left.job.top+wordCharge b.N*b.n<b.right.job.plan.dst at reserved
  have highest : b.left.job.top+(wl+wr) < b.left.job.plan.dst := by omega
  have rhs := afterAt (A:=NativePrepareBothFringeSides.code pc) (B:=finish.emit.code (endAt pc)) here
  rw [beforePairLength] at rhs
  obtain ⟨m,mt,pcDone,link,inside,mc⟩:=
    native_command_link finish (native_compress_both_with_preserved_query_journal.2 b.left.job.mode) σ w wide (observe u) z k tr P ω
      (endAt pc) u point rhs ⟨fun _ _=>rfl,rfl,rfl⟩
  let d:=run P ω u m
  have room := layout
  obtain ⟨_,_,_,_,_,_,_,_,dcommon,_,_,_,_,lastRoom,_⟩:=room
  change b.right.job.plan.dst+9*b.n ≤ b.left.job.last at lastRoom
  change b.left.header+11 ≤ p.persistentSide at space
  change ∀i,i∉insert 62 NativeExecuteJournaledArm.touched →
    (i < b.left.job.top ∨ b.left.job.top+(wl+wr) ≤ i) →
    (i < b.left.job.plan.dst ∨ b.left.job.last ≤ i) →
    (i < b.left.header+3 ∨ b.left.header+11 ≤ i) → z.mem i=(observe u).mem i at frame
  have keep (i : ℕ) (large:p.persistentSide ≤ i) : d.mem i=u.mem i := by
    have low : 128 ≤ i := by omega
    exact BitVec.eq_of_toNat_eq ((link.mem i (.inr low)).trans
      (frame i (quiet low) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))))
  have carry (x y : ℕ) (hx:p.persistentSide ≤ x) (hy:p.persistentSide ≤ y) (known : Cache)
      (h:cached u.mem x y N known) : cached d.mem x y N known := by
    intro i hi
    exact copyCell _ (keep _ (by omega)) (keep _ (by omega)) (h i hi)
  have old := arg.topFloor
  have rlog : logAt top v.log (observe d).mem := by
    intro i hi;exact (congrArg BitVec.toNat (keep _ (by omega))).trans (log i hi)
  have together : run P ω c (n+m)=d := splitTime P ω c n m
  refine ⟨n+m,wl,wr,start,middle,z,L,L',?_,wt,?_⟩
  · have bm := Nat.mul_le_mul_left (finish.emit.size+2) kt
    exact Nat.add_le_add nt (mt.trans bm)
  rw [together]
  refine ⟨pcDone,link,first,whereStart,partition,second,p9,p10,buf,(mc m le_rfl).1.trans coins,
    carry _ _ le_rfl (by omega) _ per,carry _ _ (by omega) (by omega) _ tmp,
    (link.mem 60 (.inl (by decide))).trans cur,rlog,link.input.trans (zi.trans ui),link.output.trans (zo.trans uo),?_,?_,?_,?_,?_⟩
  · have eq := frame 23 (by decide) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
    exact (BitVec.eq_of_toNat_eq ((link.mem 23 (.inl (by decide))).trans eq)).trans (preRegs _ (by decide) (by decide) (by decide))
  · have eq := frame 63 (by decide) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
    exact (BitVec.eq_of_toNat_eq ((link.mem 63 (.inl (by decide))).trans eq)).trans (preRegs _ (by decide) (by decide) (by decide))
  · intro j low heapGap slabGap headerGap skip logGap logs
    have oldDst : j < b.left.job.plan.dst ∨ b.left.job.plan.dst+3*(b.left.job.n+b.right.job.n) ≤ j := by
      change j < b.left.job.plan.dst ∨ b.left.job.last ≤ j at slabGap
      change b.right.job.plan.dst+9*(b.left.job.n+b.right.job.n) ≤ b.left.job.last at lastRoom
      omega
    exact (BitVec.eq_of_toNat_eq ((link.mem _ (.inr low)).trans (frame j (quiet low) heapGap slabGap headerGap))).trans
      (preFrame j low oldDst skip logGap logs)
  · intro j hj
    by_cases small : j<n
    · exact active _ small
    have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq];exact (inside _ (by omega)).2.2
  · intro j hj
    by_cases small : j≤n
    · have enn : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n≤n+m by omega)
      exact (peak _ small).trans (add_le_add (add_le_add le_rfl enn) le_rfl)
    have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq]
    have hn : (↑(j-n):ℕ∞) ≤ ↑m := by exact_mod_cast (show j-n ≤ m by omega)
    calc
      _ ≤ usedCells u+↑(j-n) := (mc _ (by omega)).2
      _ ≤ usedCells c+↑n+↑(7*(a.left.job.n+a.right.job.n))+↑m := add_le_add (peak n le_rfl) hn
      _ = _ := by push_cast;abel
