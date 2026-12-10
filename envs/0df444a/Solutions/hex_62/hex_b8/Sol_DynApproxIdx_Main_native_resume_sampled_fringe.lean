-- Prove2me | solution 1 for DynApproxIdx.Main.native_resume_sampled_fringe
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:49:52.990014+00:00
-- url     : https://prove2.me/submissions/262e2a43-1d4d-46ff-b48b-9852579df4b4

import Definitions.hex_12.hex_51.Def_DynApproxIdx_Main_NativeSampledFringeArm
import Theorems.hex_66.hex_5a.Thm_DynApproxIdx_Main_native_compress_with_preserved_query_journal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide
open NativeSubstringArmExecution NativeSubstringCompression NativeNumericBatch NativeNumericFormation
open NativeSampledFringeArm
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem rightAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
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

private theorem quiet {i : ℕ} (ge:128 ≤ i) : i∉NativeExecuteJournaledArm.touched := by
  unfold NativeExecuteJournaledArm.touched NativeSubstringArmExecution.changed NativeSubstringCompression.used
  unfold NativeInternedParsePass.registers
  open NativeInternedParsePass NativeNumericBatch NativeOrderedLookup SignatureArena in
    simp [loaderPairs,fillRegs,internRegs,spliceRegisters,splitRegisters,joinWorkRegs]
    omega

theorem solution : NativeSampledFringeArm.Spec := by
  intro σ w N base top pc n a p perm temp log P ω c
  dsimp only
  intro wide lay space baseTop logCap here point live initial fit cursor journal persistent transient di doo
  let u:=run P ω c n
  let finish:=NativeExecuteJournaledArm.program a.job.mode
  have fit2:=fit
  obtain ⟨_,_,_,_,_,_,_,_,tl,hl,_,_,_,_,heap,space2,_⟩:=fit2
  obtain ⟨k,words,z,L,kt,wt,tr,out,at60,zi,zo,frame⟩:=
    native_compress_with_preserved_query_journal.1 (cap σ) (top+log.length) a (TemporarySideJournal.observe u) fit cursor logCap
  have suffix := rightAt (A:=NativePrepareSerializedSidePlan.code pc) (B:=finish.emit.code (NativePrepareSerializedSidePlan.endAt pc)) here
  rw [prepLength] at suffix
  obtain ⟨m,mt,finalPC,link,inside,peak⟩:=
    native_command_link finish (native_compress_with_preserved_query_journal.2 a.job.mode) σ w wide (TemporarySideJournal.observe u) z k tr P ω
      (NativePrepareSerializedSidePlan.endAt pc) u point suffix ⟨fun _ _=>rfl,rfl,rfl⟩
  let d:=run P ω u m
  have keep (i : ℕ) (large:p.persistentSide ≤ i) : d.mem i=u.mem i := by
    have low : 128 ≤ i := by have :=lay.floor;omega
    exact BitVec.eq_of_toNat_eq ((link.mem i (.inr low)).trans
      (frame i (quiet low) (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega) (by omega) (by omega) (by omega)))
  have carry (x y : ℕ) (hx:p.persistentSide ≤ x) (hy:p.persistentSide ≤ y) (known : Cache)
      (h:cached u.mem x y N known) : cached d.mem x y N known := by
    intro i hi
    exact copyCell _ (keep _ (by omega)) (keep _ (by omega)) (h i hi)
  have old := lay
  obtain ⟨floor,ps,pf,qs,qf,bc⟩:=old
  have rlog : logAt top log (TemporarySideJournal.observe d).mem := by
    intro i hi;exact (congrArg BitVec.toNat (keep _ (by omega))).trans (journal i hi)
  have together : run P ω c (n+m)=d := splitTime P ω c n m
  refine ⟨n+m,words,L,z,?_,wt,?_⟩
  · exact Nat.add_le_add_left (mt.trans (Nat.mul_le_mul_left (finish.emit.size+2) kt)) n
  rw [together]
  refine ⟨finalPC,link,out,(peak m le_rfl).1,carry _ _ le_rfl (by omega) _ persistent,carry _ _ (by omega) (by omega) _ transient,
    (link.mem 60 (.inl (by decide))).trans at60,rlog,link.input.trans (zi.trans di),link.output.trans (zo.trans doo),?_,?_⟩
  · intro j hj
    by_cases small : j<n
    · exact live _ small
    have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq];exact (inside _ (by omega)).2.2
  · intro j hj
    by_cases small : j≤n
    · have enn : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n≤n+m by omega)
      exact (initial _ small).trans (add_le_add (add_le_add le_rfl enn) le_rfl)
    have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq]
    have hn : (↑(j-n):ℕ∞) ≤ ↑m := by exact_mod_cast (show j-n ≤ m by omega)
    calc
      _ ≤ usedCells u+↑(j-n) := (peak _ (by omega)).2
      _ ≤ usedCells c+↑n+↑(7*a.job.n)+↑m := add_le_add (initial n le_rfl) hn
      _ = _ := by push_cast;abel
