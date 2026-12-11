-- Prove2me | solution 1 for DynApproxIdx.Main.native_scan_frozen_anchor_source
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:38:55.427405+00:00
-- url     : https://prove2.me/submissions/4eebc676-a661-4352-882f-4a55611e40e7

import Definitions.hex_ca.hex_88.Def_DynApproxIdx_Main_NativeScanFrozenSource
import Theorems.hex_ef.hex_93.Thm_DynApproxIdx_Main_native_evaluate_frozen_anchor_ordinal
import Theorems.hex_57.hex_20.Thm_DynApproxIdx_Main_native_emit_live_frozen_anchor_record
import Theorems.hex_ee.hex_4b.Thm_DynApproxIdx_Main_native_measured_anchor_allocation

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeScanFrozenSource
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.FrozenAnchorCoordinates (Node readTree)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩
private theorem setting {s : NatState} {r R v : ℕ} {e : Expr}
    (small : e.small R s.mem) (val : e.eval s.mem=v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←val];exact .set small
private theorem scratchLow {i : ℕ} (hi : 128 ≤ i) : i∉scratch := by
  simp only [scratch,List.mem_cons,List.mem_nil_iff,or_false,not_or];omega

private theorem readRoot {R h root top src rank dst : ℕ} {node : Node} {refs : List ℕ}
    {s : NatState} (initial : Input R h root top src rank dst node refs s) :
    root < R ∧ MeasuredAnchorRAMLookup.stored R s.mem root (MeasuredAnchorRAMLookup.encode MeasuredAnchorRAMLookup.gapPayload node) := by
  have limit := initial.heapBefore
  have array := initial.arrayFit
  have hh := initial.heap
  unfold MeasuredAnchorArena.placed at hh
  exact ⟨by have := hh.2.1;omega,
    (native_measured_anchor_allocation R top s).1 _ _ initial.heap (by omega)⟩

private theorem scan (R h root top src rank dst : ℕ) (node : Node) (refs : List ℕ) (s : NatState)
    (ready : Input R h root top src rank dst node refs s) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 1+(10*h+13)*refs.length ∧ BEval R program s cost d ∧
      d.mem 57=rank+refs.length ∧ d.mem 58=dst+(records node rank refs).length ∧
      wordsAt d.mem dst (records node rank refs) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ i,i∉scratch → (i < dst ∨ dst+(records node rank refs).length ≤ i) → d.mem i=s.mem i := by
  induction refs generalizing rank dst s with
  | nil =>
    obtain ⟨_,_,cursor,output,limit⟩:= ready.fields
    have lengthFit := ready.arrayFit
    have room := ready.sourceBefore
    have rr : rank < R := by simp only [List.length_nil] at room lengthFit;omega
    have guard : (reg 57).small R s.mem ∧ (reg 59).small R s.mem :=
      ⟨onReg (by decide) rr cursor,onReg (by decide) (by simpa using rr) limit⟩
    have stop : (reg 59).eval s.mem ≤ (reg 57).eval s.mem := by
      change s.mem 59 ≤ s.mem 57
      rw [cursor,limit]
      simp
    exact ⟨1,s,by simp,.stop guard stop,by simpa using cursor,by simpa [records] using output,
      by simp [wordsAt,records],rfl,rfl,fun _ _ _=>rfl⟩
  | cons ptr refs ih =>
    obtain ⟨rootAt,srcAt,rankAt,dstAt,endAt⟩:=ready.fields
    obtain ⟨srcFloor,srcEnd⟩:=ready.sourceBefore
    have array := ready.arrayFit
    have topLe := ready.heapBefore
    have ptrFit := ready.referencesFit ptr (by simp)
    have rootFit := (readRoot ready).1
    have rankFit : rank+1+refs.length < R := by simp only [List.length_cons] at srcEnd;omega
    have guard : (reg 57).small R s.mem ∧ (reg 59).small R s.mem :=
      ⟨onReg (by decide) (by omega) rankAt,onReg (by decide) (by simp only [List.length_cons];omega) endAt⟩
    have keepGoing : (reg 57).eval s.mem < (reg 59).eval s.mem := by
      change s.mem 57<s.mem 59
      rw [rankAt,endAt]
      simp
    let x:=s.put 50 root
    let y:=x.put 51 rank
    have rankX : x.mem 57=rank := (updateAway s 50 57 root (by decide)).trans rankAt
    have prep : BEval R prepare s 2 y :=
      .seq (setting (r:=50) (onReg (by decide) rootFit rootAt) rootAt)
        (setting (r:=51) (onReg (by decide) (by omega) rankX) rankX)
    have framePrep (i : ℕ) (h50 : i≠50) (h51 : i≠51) : y.mem i=s.mem i :=
      (updateAway x 51 i _ h51).trans (updateAway s 50 i _ h50)
    have heap := (native_measured_anchor_allocation R top s).2.1 _ _ top y.mem ready.heap le_rfl
      (fun i hi _=>framePrep i (by omega) (by omega))
    have stored := (native_measured_anchor_allocation R top y).1 _ _ heap (by omega)
    have rootY : y.mem 50=root := (updateAway x 51 50 _ (by decide)).trans (updateAt s 50 _)
    obtain ⟨a,u,timeA,evalA,pos,posFit,alive,inputA,outputA,frameA⟩:=
      native_evaluate_frozen_anchor_ordinal.1 R h root rank node y ready.good stored rootY (updateAt x 51 _) (by omega)
    have before (i : ℕ) (skip : i∉([50,51,52,53,54] : List ℕ)) : u.mem i=s.mem i := by
      have n : i≠50 ∧ i≠51 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at skip
        exact ⟨skip.1,skip.2.1⟩
      exact (frameA i skip).trans (framePrep i n.1 n.2)
    let observed := (readTree 0 rank node).1
    let first := NativeEmitFrozenRecord.words observed.1 ptr observed.2
    let nextDst := dst+first.length
    have firstLe : first.length ≤ 2 := by simp only [first,NativeEmitFrozenRecord.words];split <;> simp
    have srcWord : s.mem (src+rank)=ptr := by simpa using ready.references 0 (by simp)
    have refSafe : src+rank < dst := by simp only [List.length_cons] at srcEnd;omega
    obtain ⟨b,v,timeB,evalB,nextDstAt,written,inputB,outputB,frameB⟩:=
      native_emit_live_frozen_anchor_record.1 R src rank dst observed.1 ptr observed.2 u
        ⟨⟨srcFloor,by omega,by omega,by simp only [List.length_cons] at array;omega,.inl refSafe⟩,
          ⟨pos ▸ posFit,ptrFit⟩,
          ⟨pos,alive,(before 56 (by decide)).trans srcAt,(before 57 (by decide)).trans rankAt,
            (before 58 (by decide)).trans dstAt,(before _ (by simp;omega)).trans srcWord⟩⟩
    let z:=v.put 57 (rank+1)
    have rankV : v.mem 57=rank :=
      (frameB 57 (by decide) (.inl (by omega))).trans ((before 57 (by decide)).trans rankAt)
    have inc : BEval R advance v 1 z :=
      setting (e:=reg 57+1) ⟨onReg (by decide) (by omega) rankV,by change 1<R;omega⟩
        (by change v.mem 57+1=_;rw [rankV])
    have simpleFrame (i : ℕ) (safe : i∉scratch) (region : i < dst ∨ nextDst ≤ i) :
        z.mem i=s.mem i := by
      simp only [scratch,List.mem_cons,List.mem_nil_iff,or_false,not_or] at safe
      refine (updateAway v 57 i _ safe.2.2.2.2.2.1).trans
        ((frameB i safe.2.2.2.2.2.2 region).trans (before i ?_))
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or]
      exact ⟨safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1,safe.2.2.2.2.1⟩
    have heapZ := (native_measured_anchor_allocation R top s).2.1 _ _ top z.mem ready.heap le_rfl
      (fun i hi low=>simpleFrame i (scratchLow hi) (.inl (by omega)))
    have moreSpace : nextDst+2*refs.length+2 < R := by
      simp only [List.length_cons] at array
      change dst+first.length+2*refs.length+2<R
      omega
    have readyZ : Input R h root top src (rank+1) nextDst node refs z := by
      refine ⟨ready.good,heapZ,by dsimp [nextDst];omega,⟨srcFloor,?_⟩,moreSpace,
        fun p hp=>ready.referencesFit p (by simp [hp]),?_,?_⟩
      · simp only [List.length_cons] at srcEnd
        dsimp [nextDst]
        omega
      · refine ⟨(simpleFrame 55 (by decide) (.inl (by omega))).trans rootAt,
          (simpleFrame 56 (by decide) (.inl (by omega))).trans srcAt,updateAt _ _ _,
          (updateAway v 57 58 _ (by decide)).trans nextDstAt,?_⟩
        have at59 := (simpleFrame 59 (by decide) (.inl (by omega))).trans endAt
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using at59
      · intro i hi
        have low : (src+(rank+1))+i < dst := by simp only [List.length_cons] at srcEnd;omega
        rw [simpleFrame _ (scratchLow (by omega)) (.inl low),show src+(rank+1)+i=src+rank+(i+1) by omega]
        exact ready.references (i+1) (by simp;omega)
    obtain ⟨c,d,timeC,evalC,outRank,outDst,suffix,inputC,outputC,frameC⟩:=
      ih (rank+1) nextDst z readyZ
    have body : BEval R step s (2+(a+(b+1))) z := .seq prep (.seq evalA (.seq evalB inc))
    have run : BEval R program s (1+(2+(a+(b+1)))+c) d := .more guard keepGoing body evalC
    have concat : records node rank (ptr::refs)=first++records node (rank+1) refs := by
      cases eq : readTree 0 rank node with
      | mk pair _ =>
        cases pair
        simp [records,first,observed,eq]
    rw [concat] at *
    refine ⟨_,d,?_,run,?_,?_,?_,inputC.trans (inputB.trans inputA),outputC.trans (outputB.trans outputA),?_⟩
    · simp only [List.length_cons,Nat.mul_succ]
      omega
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using outRank
    · simpa only [List.length_append,←Nat.add_assoc] using outDst
    · intro i hi
      by_cases headWord : i < first.length
      · rw [getElem!_pos (first++records node (rank+1) refs) i hi,List.getElem_append_left headWord,←getElem!_pos first i headWord]
        exact (frameC _ (scratchLow (by omega)) (.inl (by dsimp [nextDst];omega))).trans
          ((updateAway v 57 _ _ (by omega)).trans (written i headWord))
      · have idx : i-first.length < (records node (rank+1) refs).length := by simp only [List.length_append] at hi;omega
        rw [getElem!_pos (first++records node (rank+1) refs) i hi,List.getElem_append_right (by omega),←getElem!_pos (records node (rank+1) refs) (i-first.length) idx,show dst+i=nextDst+(i-first.length) by dsimp [nextDst];omega]
        exact suffix _ idx
    · intro i safe outside
      have lowOrHigh : i < nextDst ∨ nextDst+(records node (rank+1) refs).length ≤ i := by
        simp only [List.length_append] at outside
        dsimp [nextDst]
        omega
      have outsideFirst : i < dst ∨ nextDst ≤ i := by
        simp only [List.length_append] at outside
        dsimp [nextDst]
        omega
      exact (frameC i safe lowOrHigh).trans (simpleFrame i safe outsideFirst)

theorem solution : NativeScanFrozenSource.Spec := by
  refine ⟨scan,?_⟩
  have emitRoom := native_emit_live_frozen_anchor_record.2
  have readRoom := native_evaluate_frozen_anchor_ordinal.2
  change (64+1≤128 ∧ 65+1≤128) ∧ prepare.room ∧ NativeReadFrozenOrdinal.program.room ∧
    NativeEmitFrozenRecord.program.room ∧ advance.room
  exact ⟨by decide,by dsimp [prepare,Cmd.room,Expr.need];decide,readRoom,emitRoom,
    by dsimp [advance,Cmd.room,Expr.need];decide⟩
