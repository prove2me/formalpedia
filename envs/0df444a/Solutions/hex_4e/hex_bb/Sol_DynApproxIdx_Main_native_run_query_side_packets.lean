-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_query_side_packets
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:24:10.758137+00:00
-- url     : https://prove2.me/submissions/b723a746-178b-4c53-b9b5-c564d2f82db0

import Definitions.hex_a4.hex_12.Def_DynApproxIdx_Main_NativeRunQuerySidePackets
import Theorems.hex_43.hex_27.Thm_DynApproxIdx_Main_native_query_side_control_frame
import Theorems.hex_de.hex_d9.Thm_DynApproxIdx_Main_native_sample_emitted_query_symbols
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRunQuerySidePackets DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.TemporarySideJournal DynApproxIdx.Main.NativeLazyParseSide DynApproxIdx.Main.NativeAllQuerySides
open DynApproxIdx.Main.NativeQuerySideControl (saved request prepare finish)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem sideLength (pc : ℕ) : pc+(NativeReadSideBatch.code pc).length=NativeReadSideBatch.endAt pc := by
  rw [NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,
    NativeMaterializedQuerySide.code,List.length_append,blen,TemporarySideJournal.lookupCode,List.length_append,blen]
  change _+(4+(TemporarySideJournal.route.emit.size+12+NativeMaterializedQuerySide.save.emit.size)+NativeReadSideBatch.advance.emit.size+1)=_
  unfold NativeReadSideBatch.endAt NativeReadSideBatch.afterAdvance NativeReadSideBatch.afterLookup NativeReadSideBatch.oneAt NativeMaterializedQuerySide.lookupEnd
  omega

private theorem placement {P : Program} {pc : ℕ} (here : At P pc (NativeRunQuerySidePackets.code pc)) : Placed P pc := by
  unfold NativeRunQuerySidePackets.code at here
  rw [List.append_assoc] at here
  have rest := afterAt here
  rw [blen] at rest
  change At P (sampleAt pc) _ at rest
  refine ⟨leftAt here,leftAt rest,?_⟩
  · have final := afterAt rest
    have length : sampleAt pc+(NativePermanentSidePackets.code (sampleAt pc)).length=restoreAt pc := by
      unfold restoreAt NativePermanentSidePackets.code NativePermanentSidePackets.endAt
      rw [List.length_append,blen,←Nat.add_assoc]
      exact sideLength _
    rwa [length] at final

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
set_option maxHeartbeats 1500000 in
private theorem next_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) :
    usedCells (step P ω s) ≤ usedCells s+1 := by
  have one (i : ℕ) (v : BitVec w) :
      usedCells (s.assign i v) ≤ usedCells s+1 := by
    refine le_trans (Set.encard_le_encard (show {j : ℕ | (s.assign i v).mem j≠0} ⊆ insert i {j : ℕ | s.mem j≠0} from ?_)) (Set.encard_insert_le _ _)
    intro j h
    by_cases e : j=i
    · simp [e]
    · apply Set.mem_insert_of_mem;simpa [Config.assign,Function.update_of_ne e] using h
  have persist (t : Config w) (e : t.mem=s.mem) : usedCells t ≤ usedCells s+1 := by simp [usedCells,e]
  cases a : P[s.pc]? with
  | none => simpa [step,a] using persist s rfl
  | some op =>
    cases op <;> simp only [step,a]
    all_goals first | apply one | apply persist _ rfl | (split <;> first | apply one | exact persist _ rfl)

private theorem run_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (i : ℕ) :
    usedCells (run P ω s i) ≤ usedCells s+i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [consecutive]
    change usedCells (step P ω _) ≤ _
    exact (next_cells P ω _).trans (by simpa only [Nat.cast_succ,←add_assoc] using add_le_add_left ih 1)

private theorem observed {w : ℕ} (u : Config w) : Matches (observe u) (view u) := ⟨fun _ _=>rfl,rfl,rfl⟩

private theorem cellTransport {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;> simpa [cell,side,flag] using h

theorem solution : NativeRunQuerySidePackets.Spec := by
  intro σ w frame N base src cursor work top pc ids p perm temp P ω c ready entry here trace
  have placed := placement here
  let controls:=saved.map (observe c).mem
  let config:=values p cursor work top
  obtain ⟨low,fit,frameAt⟩:=ready.runway
  obtain ⟨loTop,loWork,loCursor⟩:=ready.lower
  obtain ⟨cursorEnd,workEnd,logEnd,pSideEnd,pFlagEnd,qSideEnd,qFlagEnd⟩:=ready.separation
  obtain ⟨a,stepA,a63,spilled,aFields,a30,a29,a57,ai,ao,heapA⟩:=native_query_side_control_frame.1
    (cap σ) frame controls config (observe c) low fit frameAt rfl rfl ready.registers ready.frameAt
  obtain ⟨t₁,t₁Bound,pc₁,agree₁,early₁,peak₁⟩:=native_command_link prepare native_query_side_control_frame.2.2.1
    σ w ready.widths.1 _ a 14 stepA P ω pc c entry placed.pre (observed c)
  let c₁:=run P ω c t₁
  have frm₁ : (c₁.mem 63).toNat=frame := (agree₁.mem _ (Or.inl (by decide))).trans a63
  have fields₁ : request.map (observe c₁).mem=config := by
    rw [←aFields]
    apply List.map_congr_left
    intro j h
    exact agree₁.mem j (.inl (by simp [request] at h;omega))
  have setup := ready.input c₁ frm₁ fields₁ ((agree₁.mem _ (Or.inl (by decide))).trans a30)
    ((agree₁.mem _ (Or.inl (by decide))).trans a29) ((agree₁.mem _ (Or.inl (by decide))).trans a57)
    (fun j lo off=>BitVec.eq_of_toNat_eq ((agree₁.mem _ (.inr lo)).trans (heapA _ lo off)))
  have arg := setup
  obtain ⟨_,_,_,_,_,_,layout,idsFit,_,topFit,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=arg
  have coin₁ : c₁.coinPos=c.coinPos := (peak₁ t₁ le_rfl).1
  obtain ⟨t₂,t₂Bound,pc₂,coins,temp₂,perm₂,actual,journal,log,bi,bo,frm₂,heap₂,early₂,peak₂⟩:=
    native_sample_emitted_query_symbols σ w N base src cursor work top (sampleAt pc) ids p perm temp P ω c₁ setup placed.sample pc₁
  let c₂:=run P ω c₁ t₂
  rw [coin₁] at coins temp₂ actual journal log heap₂
  have framed : (observe c₂).mem 63=frame := (congrArg BitVec.toNat frm₂).trans frm₁
  have journalTrace := native_compose_query_side_visits w p perm temp ω c.coinPos ids
  have logSize : trace.log.length≤2*ids.length := journalTrace.2.2.2.1
  have logWrites (j : ℕ) (written : j∈trace.log) : j<frame := by
    obtain ⟨id,hit,side⟩:=journalTrace.2.2.2.2 _ written
    have := idsFit id hit
    rcases side with rfl|rfl <;> omega
  have keepFrame (j : ℕ) (hi : frame≤j) : c₂.mem j=c₁.mem j :=
    heap₂ _ (by omega) (.inr (by omega)) (fun k h=>by have := idsFit k h;omega)
      (.inr (by omega)) (fun h=>by have := logWrites _ h;omega)
  have spill : wordsAt (observe c₂).mem (frame+6) controls := by
    intro j h
    rw [show (observe c₂).mem (frame+6+j)=(observe c₁).mem (frame+6+j) from
      congrArg BitVec.toNat (keepFrame _ (by omega))]
    exact (agree₁.mem _ (Or.inr (by omega))).trans (spilled j h)
  have valuesFit : ∀j∈controls,j<cap σ := fun j h=>ready.registers _ (List.mem_append_left _ h)
  obtain ⟨v,stepC,v63,latest,restore,vi,vo,heap₃⟩:=native_query_side_control_frame.2.1
    (cap σ) frame (top+trace.log.length) controls (observe c₂) low fit framed journal
    (by omega) (by simp [controls,saved]) valuesFit spill
  obtain ⟨t₃,t₃Bound,pc₃,agree₃,early₃,peak₃⟩:=native_command_link finish native_query_side_control_frame.2.2.2
    σ w ready.widths.2 _ v 5 stepC P ω (restoreAt pc) c₂ pc₂ placed.resume (observed c₂)
  let d:=run P ω c₂ t₃
  have ran : run P ω c (t₁+(t₂+t₃))=d := by unfold d;rw [consecutive,consecutive]
  have heapAfter (j : ℕ) (lo : 128≤j) (ne : j≠frame+16) : d.mem j=c₂.mem j :=
    BitVec.eq_of_toNat_eq ((agree₃.mem j (.inr lo)).trans (heap₃ j lo ne))
  have copy (side flag : ℕ) (hiS : side+N≤frame) (hiF : flag+N≤frame) (loS : 128 ≤ side) (loF : 128≤flag)
      (cache : Cache) (old : cached c₂.mem side flag N cache) : cached d.mem side flag N cache := by
    intro i h
    exact cellTransport (cache i) (heapAfter _ (by omega) (by omega)) (heapAfter _ (by omega) (by omega)) (old i h)
  have lowP := layout.floor
  have lowPF : 128 ≤ p.persistentFlag := by have := layout.pside;omega
  have lowQ : 128 ≤ p.querySide := by have := layout.pflag;omega
  have lowQF : 128 ≤ p.queryFlag := by have := layout.qside;omega
  have bound : t₁+(t₂+t₃)≤budget ids.length := by unfold budget;omega
  refine ⟨t₁+(t₂+t₃),bound,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ran]
    exact pc₃
  · rw [ran]
    exact (peak₃ t₃ le_rfl).1.trans coins
  · rw [ran]
    exact (agree₃.mem _ (Or.inl (by decide))).trans v63
  · rw [ran]
    exact copy _ _ pSideEnd pFlagEnd lowP lowPF perm perm₂
  · rw [ran]
    exact copy _ _ qSideEnd qFlagEnd lowQ lowQF trace.cache temp₂
  · intro j h
    rw [ran]
    obtain ⟨b,allowed,word⟩:=actual j h
    have id := idsFit j h
    exact ⟨b,allowed,(heapAfter _ (by omega) (by omega)).trans word⟩
  · rw [ran]
    exact (agree₃.mem _ (.inr (by omega))).trans latest
  · rw [ran]
    intro j h
    have extent : j<trace.log.length := h
    exact (congrArg BitVec.toNat (heapAfter _ (by omega) (by omega))).trans (log j h)
  · rw [ran]
    change saved.map (observe d).mem=controls
    rw [←restore]
    apply List.map_congr_left
    intro j hj
    exact agree₃.mem j (.inl (by simp [saved] at hj;omega))
  · rw [ran]
    exact agree₃.input.trans (vi.trans (bi.trans (agree₁.input.trans ai)))
  · rw [ran]
    exact agree₃.output.trans (vo.trans (bo.trans (agree₁.output.trans ao)))
  · intro j lo cursorFrame workFrame journalFrame miss savedFrame pointer
    rw [ran]
    exact (heapAfter j lo pointer).trans ((heap₂ j lo cursorFrame workFrame journalFrame miss).trans
      (BitVec.eq_of_toNat_eq ((agree₁.mem j (.inr lo)).trans (heapA j lo savedFrame))))
  · intro j lt
    by_cases earlier : j<t₁
    · exact (early₁ _ earlier).2.2
    · by_cases mid : j<t₁+t₂
      · rw [show j=t₁+(j-t₁) by omega,consecutive]
        exact early₂ _ (by omega)
      · rw [show j=t₁+(t₂+(j-(t₁+t₂))) by omega,consecutive,consecutive]
        exact (early₃ _ (by omega)).2.2
  · intro j le
    exact (run_cells P ω c j).trans (add_le_add_right (ENat.natCast_le_natCast.mpr le) _)
