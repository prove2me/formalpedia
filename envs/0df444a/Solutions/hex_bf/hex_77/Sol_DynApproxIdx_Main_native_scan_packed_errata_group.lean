-- Prove2me | solution 1 for DynApproxIdx.Main.native_scan_packed_errata_group
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:26:02.969375+00:00
-- url     : https://prove2.me/submissions/b43a656a-2315-4355-9dca-459990e8852d

import Definitions.hex_25.hex_cc.Def_DynApproxIdx_Main_NativeErrataPackedGroup
import Theorems.hex_c8.hex_34.Thm_DynApproxIdx_Main_native_prepare_errata_payload_row

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPackedGroup DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataBucketCopies (init Frame Layout scratch ReadyRow)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt makeEntry forms)
open DynApproxIdx.Main.NativePublishTerminalCatalog (Entry)
open DynApproxIdx.Main.NativeErrataPayload (Form pieces tasks material)
open DynApproxIdx.Main.NativeCatalogSliceBatch (Task capacity Live result)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data window extent)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem dataLength (xs : List NativeCatalogSlice.Slice) : (data xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [data,NativeCatalogSlice.words] at ih ⊢
    omega

private theorem highOutside {j : ℕ} (hj : 128 ≤ j) : j∉scratch := by
  simp [scratch,NativeErrataPayloadRowInput.scratch,NativeErrataDivergenceEntries.scratch,NativeConstructErrataEntry.scratch,
    NativeCatalogSliceBatch.scratch,NativeCatalogSliceWindow.scratch]
  omega

private theorem slotMono (base stride : ℕ) {i j : ℕ} (h : i ≤ j) :
    vectorAt base stride i ≤ vectorAt base stride j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left stride h) base

private theorem prefixFrame {rows links vectors stride table total w s d}
    (keep : Frame rows links vectors stride table total w s d) : Frame rows links vectors stride table total 0 s d := by
  intro j no b l v t
  exact keep j no (by unfold rowAt at *;omega) (by omega)
    (by have z:=slotMono vectors stride (Nat.zero_le w);omega) t

private theorem nextEntry {db rest : List Entry} (x : Entry) (i : ℕ) (tail : db.drop i=x::rest) :
    db[i]?=some x := by
  have h:=congrArg (fun z : List Entry=>z[0]?) tail
  simpa [List.getElem?_drop] using h

private theorem scan {back R ordered parent rows links vectors stride table ref plan db}
    {I : NatState→Prop} (initial : NatState)
    (ready : Input back R ordered parent rows links vectors stride table ref plan db I initial)
    (pending : List Entry) (i written : ℕ) (s : NatState) (valid : I s)
    (tail : db.drop i=pending) (left : i+pending.length=db.length) (budget : written+3*pending.length ≤ 3*db.length)
    (ci : s.mem 49=i) (cw : s.mem 50=written) :
    let out:=contents plan pending
    ∃ (cost : ℕ) (d : NatState),cost ≤ (3*(18*stride+64)+12)*pending.length+1 ∧ BEval R (loop plan) s cost d ∧
      d.mem 50=written+out.length ∧ (∀j x f,out[j]?=some (x,f) → Recorded back ref plan rows links vectors stride (written+j) x f d) ∧
      I d ∧ d.input=s.input ∧ d.output=s.output ∧ Frame rows links vectors stride table (3*db.length) written s d := by
  intro out
  have ⟨rLo,lLo,vLo,tLo⟩:=ready.layout.low
  have ⟨rHi,lHi,vHi,strideFit⟩:=ready.layout.high
  have ⟨rowLink,rowVec,linkVec⟩:=ready.layout.separate
  obtain ⟨tableRow,tableLink,tableVec⟩:=ready.layout.scratchApart
  induction pending generalizing i written s with
  | nil =>
    have eq : i=db.length := by simpa using left
    have vi:=regVal (R:=R) s 49 i (by decide) ci (by omega)
    have vn:=regVal (R:=R) s 39 db.length (by decide) (ready.size s valid) (by omega)
    have stop : BEval R (loop plan) s 1 s := .stop ⟨vi.2,vn.2⟩ (by rw [vi.1,vn.1,eq])
    exact ⟨1,s,by simp,stop,by simpa [out,contents] using cw,by simp [out,contents],valid,rfl,rfl,fun _ _ _ _ _ _=>rfl⟩
  | cons x rest ih =>
    have isLive : i < db.length := by simp at left;omega
    have vi:=regVal (R:=R) s 49 i (by decide) ci (by omega)
    have vn:=regVal (R:=R) s 39 db.length (by decide) (ready.size s valid) (by omega)
    let fs:=plan.forms x
    let made:=fs.length
    have nfit : made≤3 := ready.shape x (List.mem_of_mem_drop (l:=db) (i:=i) (by simp [tail]))
    have groupBounds : written+3 ≤ 3*db.length := by simp at budget;omega
    have onRow := nextEntry x i tail
    obtain ⟨id,row,dispatch⟩:=ready.decode s valid i written x onRow (by rw [←left];omega) ci cw
    obtain ⟨u,prep,u33,u41,u42,u43,u44,ip,ot,preserve⟩:=native_prepare_errata_payload_row.1
      R ordered parent i id written rows links vectors stride x s row
    obtain ⟨a,v,ab,run,added,entries,vp,vo,frame⟩:=dispatch u ⟨u33,u41,u42,u43,u44,preserve⟩
    have wi : v.mem 49=i :=
      (frame 49 (by decide) (Or.inl (by unfold rowAt;omega)) (Or.inl (by omega)) (Or.inl (by unfold vectorAt;omega))
        (Or.inl (by omega))).trans ((preserve 49 (by decide)).trans ci)
    have ww : v.mem 50=written :=
      (frame 50 (by decide) (Or.inl (by unfold rowAt;omega)) (Or.inl (by omega)) (Or.inl (by unfold vectorAt;omega))
        (Or.inl (by omega))).trans ((preserve 50 (by decide)).trans cw)
    have updateCount : v.mem 36=made := added
    obtain ⟨u',advance,ui,uw,uiIn,uiOut,saved⟩:=native_prepare_errata_payload_row.2.1 R i written made v
      (by omega) (by omega) (by omega) wi ww updateCount
    have outerVector : vectorAt vectors stride (written+3) ≤ vectorAt vectors stride (3*db.length) :=
      slotMono _ _ groupBounds
    have vectorEq : vectorAt vectors stride (written+3)=vectorAt vectors stride written+3*stride := by
      unfold vectorAt
      rw [Nat.mul_add,Nat.mul_comm stride 3,Nat.add_assoc]
    have sameStep : Frame rows links vectors stride table (3*db.length) written s u' := by
      intro j no rr ll vv tt
      have ex (k : ℕ) (mem : k∈scratch) : j≠k := fun eq=>no (eq ▸ mem)
      have readNo : j∉NativeErrataPayloadRowInput.scratch := by intro hh;exact no (by simp [scratch,hh])
      have divNo : j∉NativeErrataDivergenceEntries.scratch := by intro hh;exact no (by simp [scratch,hh])
      have vecOff : j < vectorAt vectors stride written ∨ vectorAt vectors stride written+3*stride ≤ j := by
        rw [vectorEq] at outerVector
        omega
      exact (saved _ (ex 49 (by decide)) (ex 50 (by decide))).trans
        ((frame j divNo (by unfold rowAt at *;omega) (by omega) vecOff tt).trans (preserve j readNo))
    have validU := ready.stable s u' valid (prefixFrame sameStep)
    have tailU : db.drop (i+1)=rest := by rw [←List.tail_drop,tail,List.tail_cons]
    have nextLeft : i+1+rest.length=db.length := by simp at left;omega
    have nextBudget : written+made+3*rest.length ≤ 3*db.length := by simp at budget;omega
    obtain ⟨b,d,bb,recurse,finalCount,sub,validD,di,doo,fd⟩:=ih (i+1) (written+made) u' validU tailU nextLeft nextBudget ui uw
    have glue : out=((fs.map fun f=>(x,f))++contents plan rest) := rfl
    have oldRowsEnd : rowAt rows (written+made) ≤ rowAt rows (3*db.length) := by unfold rowAt;omega
    have oldVecEnd : vectorAt vectors stride (written+made) ≤ vectorAt vectors stride (3*db.length) :=
      slotMono _ _ (by omega)
    have before (addr : ℕ)
        (old : (rowAt rows written ≤ addr ∧ addr < rowAt rows (written+made)) ∨
          (links+written ≤ addr ∧ addr < links+written+made) ∨
          (vectorAt vectors stride written ≤ addr ∧ addr < vectorAt vectors stride (written+made))) :
        d.mem addr=v.mem addr := by
      have addrLo : 128 ≤ addr := by unfold rowAt vectorAt at old;omega
      have rowOff : addr < rowAt rows (written+made) ∨ rowAt rows (3*db.length) ≤ addr := by
        have left := slotMono vectors stride (Nat.zero_le written)
        unfold vectorAt at left
        rcases old with rr | ll | vv
        · exact Or.inl rr.2
        · unfold rowAt at *;omega
        · have vb : vectors ≤ vectorAt vectors stride written := by unfold vectorAt;omega
          have rb : rows ≤ rowAt rows (written+made) := by unfold rowAt;omega
          omega
      have linkOff : addr < links+(written+made) ∨ links+3*db.length ≤ addr := by
        have vb : vectors ≤ vectorAt vectors stride written := by unfold vectorAt;omega
        have rb : rows ≤ rowAt rows written := by unfold rowAt;omega
        rcases old with rr | ll | vv <;> omega
      have vecOff : addr < vectorAt vectors stride (written+made) ∨ vectorAt vectors stride (3*db.length) ≤ addr := by
        have vb : vectors ≤ vectorAt vectors stride (written+made) := by unfold vectorAt;omega
        have rb : rows ≤ rowAt rows written := by unfold rowAt;omega
        rcases old with rr | ll | vv <;> omega
      have tempOff : addr < table ∨ table+12 ≤ addr := by
        have vb : vectors ≤ vectorAt vectors stride written := by unfold vectorAt;omega
        have rb : rows ≤ rowAt rows written := by unfold rowAt;omega
        rcases old with rr | ll | vv <;> omega
      exact (fd addr (highOutside addrLo) rowOff linkOff vecOff tempOff).trans
        (saved addr (by omega) (by omega))
    have stageRun : BEval R (iteration plan) s (5+(a+2)) u' := .seq prep (.seq run advance)
    refine ⟨1+(5+(a+2))+b,d,?_,.more ⟨vi.2,vn.2⟩ (by rw [vi.1,vn.1];exact isLive) stageRun recurse,?_,?_,
      validD,di.trans (uiIn.trans (vp.trans ip)),doo.trans (uiOut.trans (vo.trans ot)),?_⟩
    · change a ≤ (18*stride+64)*made+4 at ab
      have extra := Nat.mul_le_mul_left (18*stride+64) nfit
      rw [Nat.mul_comm (18*stride+64) 3] at extra
      rw [List.length_cons,Nat.mul_succ]
      omega
    · rw [glue,List.length_append,List.length_map,←Nat.add_assoc]
      exact finalCount
    · intro j y f hit
      rw [glue] at hit
      by_cases jb : j < made
      · have first : j < (fs.map fun f=>(x,f)).length := by simpa using jb
        rw [List.getElem?_append_left first,List.getElem?_map] at hit
        cases find : fs[j]? with
        | none => simp [find] at hit
        | some g =>
          rw [find] at hit
          change some (x,g)=some (y,f) at hit
          have bridge := Option.some.inj hit
          have e1 : y=x := (congrArg Prod.fst bridge).symm
          have e2 : f=g := (congrArg Prod.snd bridge).symm
          subst y
          subst f
          obtain ⟨⟨keyV,descV,vecV⟩,partBound⟩:=entries j g find
          let entry:=makeEntry back ref x (plan.depth x) rows vectors stride (written+j) g
          have relabel : makeEntry back ref x (plan.depth x) (rowAt rows written) (vectorAt vectors stride written) stride j g=entry := by
            simp only [entry,makeEntry,rowAt,vectorAt,Nat.mul_add,Nat.add_assoc]
          rw [relabel] at keyV descV vecV
          change 6*entry.key.slices.length ≤ stride at partBound
          rw [Nat.add_assoc] at keyV
          change d.mem (links+(written+j))=entry.key.descriptor ∧
            wordsAt d.mem entry.key.descriptor (entry.descriptor back) ∧ wordsAt d.mem entry.key.vector (data entry.key.slices)
          refine ⟨(before _ (Or.inr (Or.inl ⟨by omega,by omega⟩))).trans keyV,?_,?_⟩
          · intro p pFit
            change p < 4 at pFit
            have low : rowAt rows written ≤ entry.key.descriptor+p := by change rows+4*written ≤ rows+4*(written+j)+p;omega
            have hi : entry.key.descriptor+p < rowAt rows (written+made) := by
              change rows+4*(written+j)+p < rows+4*(written+made)
              omega
            exact (before _ (Or.inl ⟨low,hi⟩)).trans (descV p pFit)
          · intro p pFit
            have rel : p < 6*entry.key.slices.length := by simpa only [dataLength] using pFit
            have lo := slotMono vectors stride (by omega : written ≤ written+j)
            have next := slotMono vectors stride (by omega : written+j+1 ≤ written+made)
            have oneStep : vectorAt vectors stride (written+j+1)=entry.key.vector+stride := by
              change vectors+stride*(written+j+1)=vectors+stride*(written+j)+stride
              rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
            rw [oneStep] at next
            have low : vectorAt vectors stride written ≤ entry.key.vector+p := by
              change vectorAt vectors stride written ≤ vectorAt vectors stride (written+j)+p
              omega
            exact (before _ (Or.inr (Or.inr ⟨low,by omega⟩))).trans (vecV p pFit)
      · have beyond : (fs.map fun f=>(x,f)).length ≤ j := by simpa only [List.length_map] using (show made ≤ j by omega)
        rw [List.getElem?_append_right beyond,List.length_map] at hit
        have checked := sub (j-made) y f hit
        rwa [show written+made+(j-made)=written+j by omega] at checked
    · intro j no rr ll vv tt
      have rd : j < rowAt rows (written+made) ∨ rowAt rows (3*db.length) ≤ j := by unfold rowAt at *;omega
      have vd : j < vectorAt vectors stride (written+made) ∨ vectorAt vectors stride (3*db.length) ≤ j := by
        have z:=slotMono vectors stride (by omega : written ≤ written+made)
        omega
      exact (fd j no rd (by omega) vd tt).trans (sameStep j no rr ll vv tt)

theorem solution : NativeErrataPackedGroup.Spec := by
  constructor
  · intro back R ordered parent rows links vectors stride table ref plan db I s ready out
    have lo:=ready.layout.low.1
    have hi:=ready.layout.high.1
    unfold rowAt at hi
    let u:=(s.put 49 0).put 50 0
    have pos : 0 < R := by omega
    have first : BEval R init s 2 u := .seq (.set pos) (.seq (.set pos) (.skip _))
    have initial : Frame rows links vectors stride table (3*db.length) 0 s u := by
      intro j no _ _ _ _
      have p : j≠49 := by rintro rfl;exact no (by decide)
      have q : j≠50 := by rintro rfl;exact no (by decide)
      simp [u,NatState.put,Function.update_of_ne p,Function.update_of_ne q]
    obtain ⟨j,d,jb,run,count,rowsD,valid,ip,ot,keep⟩:=scan s ready db 0 0 u (ready.stable s u ready.valid initial)
      (by simp) (by simp) (by simp) (by simp [u,NatState.put]) (by simp [u,NatState.put])
    refine ⟨2+j,d,by omega,.seq first run,by simpa using count,?_,by simpa using rowsD,valid,ip,ot,
      fun k no a b c e=>(keep k no a b c e).trans (initial k no a b c e)⟩
    intro k kb
    have inRange : k < out.length := by simpa using kb
    let p : Entry × Form := out[k]
    have h : out[k]?=some (p.1,p.2) := by simp [p,List.getElem?_eq_getElem inRange]
    have actual := (rowsD k p.1 p.2 h).1
    change d.mem (links+(0+k))=rowAt rows (0+k) at actual
    have right : ((List.range out.length).map (rowAt rows))[k]! = rowAt rows k := by
      simp [getElem!_pos ((List.range out.length).map (rowAt rows)) k kb]
    simpa [right] using actual
  · intro plan allowed
    have start : init.room := by dsimp [init,cmds,Cmd.room,Expr.need];decide
    exact ⟨start,⟨by decide,by decide⟩,native_prepare_errata_payload_row.2.2.1,
      allowed,native_prepare_errata_payload_row.2.2.2⟩

