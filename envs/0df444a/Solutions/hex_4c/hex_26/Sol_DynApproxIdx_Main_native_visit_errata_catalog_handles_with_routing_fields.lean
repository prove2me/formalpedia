-- Prove2me | solution 1 for DynApproxIdx.Main.native_visit_errata_catalog_handles_with_routing_fields
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:37.536125+00:00
-- url     : https://prove2.me/submissions/1828b1f7-246d-4b56-af19-183dfe246ec5

import Definitions.hex_bb.hex_a6.Def_DynApproxIdx_Main_NativeErrataCatalogVisitRouting
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_8a.hex_2d.Thm_DynApproxIdx_Main_native_load_errata_subtree_rank_range
import Theorems.hex_e7.hex_98.Thm_DynApproxIdx_Main_native_load_errata_pivot_rank_window
import Theorems.hex_b8.hex_54.Thm_DynApproxIdx_Main_native_errata_routing_tree_shape

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCatalogVisit DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataSubtreeRanks (offset width)
open DynApproxIdx.Main.NativeErrataCatalogHandles (handlesOf)
open DynApproxIdx.Main.NativeErrataRoutingShape (Shape AtRank)
open DynApproxIdx.Main.WeightedGroups (Item Tree mass)
set_option maxHeartbeats 1500000

private theorem atFrame {base k n : ℕ} {u v : NatState} {xs : List ℕ}
    (data : wordsAt u.mem (base+k) xs) (size : xs.length=n)
    (keep : ∀j,base+k ≤ j → j < base+k+n → v.mem j=u.mem j) : wordsAt v.mem (base+k) xs := by
  intro i hi
  exact (keep _ (by omega) (by omega)).trans (data i hi)

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,128 ≤ j → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · intro j low
    exact preserve j (fun h=>by have := range j h;omega)

private theorem shapeLeaves {start : ℕ} {bs : List Item} {t : NativeErrataRoutingNode.Task} {x : Tree}
    (shape : Shape start bs t x) :
    (t.count=0 ∧ x=.empty) ∨ ∃ l key r,x=.node l key r ∧ 0 < t.count ∧
      ∀ i,AtRank start bs t i → bs[i]! =key := by
  cases shape with
  | leaf _ _ zero => exact Or.inl ⟨zero,rfl⟩
  | @fork t l r index hi bound pick left right =>
    have lo:=pick.1
    have top:=pick.2.1
    refine Or.inr ⟨l,bs[index],r,rfl,by omega,?_⟩
    intro i atRank
    have eq:=native_errata_routing_tree_shape.2.2.1 start bs t i index atRank pick
    rw [eq]
    exact List.getElem!_of_getElem? (List.getElem?_eq_getElem hi)

private theorem cursorRoom (r : ℕ) (h : r∈cursorRegisters) : r < 63 := by simp [cursorRegisters] at h;omega
private theorem pivotRoom (r : ℕ) (h : r∈pivotRegisters) : r < 63 := by simp [pivotRegisters] at h;omega

private theorem bump {R i : ℕ} (u : NatState) (was : u.mem 41=i) (fit : i+1 < R) :
    ∃ d,BEval R (incr 41) u 1 d ∧ d.mem 41=i+1 ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠41 → d.mem j=u.mem j := by
  let d:=u.put 41 (i+1)
  have next : (reg 41+1).eval u.mem=i+1 := by change u.mem 41+1=_;rw [was]
  have ok : (reg 41+1).small R u.mem := ⟨⟨Or.inl (by decide),was.symm ▸ (by omega : i < R)⟩,by change 1 < R;omega⟩
  have eval : BEval R (incr 41) u 1 d := by rw [show d=u.put 41 ((reg 41+1).eval u.mem) from by rw [next]];exact .set ok
  exact ⟨d,eval,by simp [d,NatState.put],rfl,rfl,fun _ ne=>by simp [d,NatState.put,Function.update_of_ne ne]⟩

private theorem branch {R frame table start bank : ℕ} {bs : List Item} {ids : List ℕ}
    {job : NativeErrataRoutingBuild.Job} {pivot : Cmd} {bound : ℕ}
    {I : List GroupRouting.Piece→NatState→Prop} {prior : List GroupRouting.Piece} {s : NatState}
    (shape : Shape start bs job.1 job.2) (large : 128 ≤ frame) (space : frame+12 < R)
    (count : s.mem 11=job.1.count) (fits : job.1.count < R) (base : s.mem 63=frame)
    (before : I (prior++[.sub job.2]) s)
    (canRead : 0 < job.1.count → NativeErrataPivotBucket.Input R table start bank bs ids job.1 job.2 s)
    (runPivot : ∀(l r : Tree) (key : Item),job.2=.node l key r →
      ∀ (i : ℕ) (u : NatState),I (prior++[.sub job.2]) u → u.mem 63=frame → AtRank start bs job.1 i →
      bs[i]! = key → u.mem 41=i → u.mem 11=key.1 → u.mem 9=key.2 → u.mem 8=bank+mass (bs.take i) →
      wordsAt u.mem (bank+mass (bs.take i)) ((ids.drop (mass (bs.take i))).take key.2) →
      ∃ (cost : ℕ) (v : NatState),cost ≤ bound ∧ BEval R pivot u cost v ∧ StateAfter frame I (prior++handlesOf job) u v)
    (stable : ∀(xs : List GroupRouting.Piece) u v,I xs u → v.mem 63=frame →
      (∀j,128 ≤ j → j < frame ∨ frame+12 ≤ j → v.mem j=u.mem j) → I xs v) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 7+bound ∧ BEval R (pivotBranch pivot) s cost d ∧ StateAfter frame I (prior++handlesOf job) s d := by
  have ok : (0 : Expr).small R s.mem ∧ (reg 11).small R s.mem :=
    ⟨by change 0 < R;omega,Or.inl (by decide),count.symm ▸ fits⟩
  rcases shapeLeaves shape with ⟨zero,empty⟩ | ⟨l,key,r,node,live,selected⟩
  · have no : (reg 11).eval s.mem ≤ (0 : Expr).eval s.mem := by change s.mem 11 ≤ 0;rw [count,zero]
    refine ⟨1,s,by omega,.no ok no (.skip s),?_,⟨base,fun _ _ _=>rfl⟩,rfl,rfl⟩
    simpa [handlesOf,empty] using before
  · have yes : (0 : Expr).eval s.mem < (reg 11).eval s.mem := by change 0 < s.mem 11;simpa only [count] using live
    obtain ⟨index,u,_,pivotRank,rank,fetch,tag,n,ptr,data,len,ui,uo,preserve⟩:=
      native_load_errata_pivot_rank_window.1 R table start bank bs ids job.1 job.2 s (canRead live)
    have keyEq:=selected index pivotRank
    rw [keyEq] at tag n data len
    have frameU : u.mem 63=frame := (preserve 63 (by decide)).trans base
    have high (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j := by
      apply preserve
      simp [NativeErrataPivotBucket.scratch,NativeErrataBucketInput.scratch]
      omega
    obtain ⟨cost,d,cb,run,after,hold,di,doo⟩:=runPivot l r key node index u
      (stable _ s u before frameU (fun j lo _=>high j lo)) frameU pivotRank keyEq rank tag (n.trans len) ptr data
    refine ⟨1+(6+cost),d,by omega,.yes ok yes (.seq fetch run),after,⟨hold.1,?_⟩,di.trans ui,doo.trans uo⟩
    intro j lo hi
    exact (hold.2 j lo hi).trans (high j (by omega))

theorem solution : NativeErrataCatalogVisitRouting.Spec := by
  constructor
  · intro R frame table start bank logBase i bs ids log job sub pivot subCost pivotCost I prior s ready
    obtain ⟨base,tableS,logS,indexS,startS,bankS,limitS⟩:=ready.initial
    obtain ⟨frameLo,frameHi⟩:=ready.saveFit
    have readS := ready.read s ready.current ready.initial
    have startFit := ready.startFit
    have tableFit := readS.finite.1
    have bankFit := readS.finite.2.1
    have logFit := readS.finite.2.2
    have range : i < log.length := (List.getElem?_eq_some_iff.mp ready.jobAt).choose
    let cursor:=[table,logBase,i,start,bank,log.length]
    have cursorS : cursorRegisters.map s.mem=cursor := by simp [cursorRegisters,cursor,tableS,logS,indexS,startS,bankS,limitS]
    have bounded (x : ℕ) (h : x∈cursor) : x < R := by simp [cursor] at h;omega
    have saveOk (r : ℕ) (h : r∈cursorRegisters) : r < 63 ∧ s.mem r < R := by
      refine ⟨cursorRoom r h,bounded _ ?_⟩
      rw [←cursorS]
      exact List.mem_map.mpr ⟨r,h,rfl⟩
    obtain ⟨a,saveRun,cursorA,aBase,ai,ao,saveFrame⟩:=native_save_and_restore_errata_call_frame.1 R frame 0 cursorRegisters s
      frameLo (by change frame+0+6 < R;omega) base saveOk
    rw [cursorS,Nat.add_zero] at cursorA
    have lowSave (j : ℕ) (lo : j < 128) : a.mem j=s.mem j := saveFrame j (Or.inl (by omega))
    have aLayout : layout frame logBase table start bank i log.length a :=
      ⟨aBase,(lowSave 3 (by decide)).trans tableS,(lowSave 40 (by decide)).trans logS,(lowSave 41 (by decide)).trans indexS,
        (lowSave 42 (by decide)).trans startS,(lowSave 43 (by decide)).trans bankS,(lowSave 44 (by decide)).trans limitS⟩
    have aPrior := ready.stable _ s a ready.current aBase (fun j _ h=>saveFrame j (by change j < frame+0 ∨ frame+0+6 ≤ j;omega))
    obtain ⟨c,b,cb,loadRun,fromB,numB,widthB,lowB,countB,nodeB,rankB,bi,bo,loadFrame⟩:=
      native_load_errata_subtree_rank_range.1 R table start bank logBase i bs ids log job a (ready.read a aPrior aLayout)
    have bBase : b.mem 63=frame := (loadFrame _ (by decide)).trans aBase
    have bPrior := ready.stable _ a b aPrior bBase (fun j lo _=>loadFrame j (by simp [NativeErrataSubtreeRanks.scratch];omega))
    have cursorB : wordsAt b.mem frame cursor := by
      intro j jb
      exact (loadFrame (frame+j) (by simp [NativeErrataSubtreeRanks.scratch];omega)).trans (cursorA j jb)
    let fields:=[table,job.1.low,job.1.count,job.1.node,start,bank]
    have fieldsB : pivotRegisters.map b.mem=fields := by
      have b3 : b.mem 3=table := (loadFrame _ (by decide)).trans aLayout.2.1
      have b42 : b.mem 42=start := (loadFrame _ (by decide)).trans aLayout.2.2.2.2.1
      have b43 : b.mem 43=bank := (loadFrame _ (by decide)).trans aLayout.2.2.2.2.2.1
      simp [pivotRegisters,fields,b3,lowB,countB,nodeB,b42,b43]
    have scope : job.1.low+job.1.count ≤ bs.length ∧ job.1.node < R := readS.bounds
    have fieldsBound (x : ℕ) (h : x∈fields) : x < R := by simp [fields] at h;omega
    have fieldFit (r : ℕ) (h : r∈pivotRegisters) : r < 63 ∧ b.mem r < R := by
      refine ⟨pivotRoom r h,fieldsBound _ ?_⟩
      rw [←fieldsB]
      exact List.mem_map.mpr ⟨r,h,rfl⟩
    obtain ⟨u,saveField,fieldsU,uBase,ui,uo,fieldFrame⟩:=native_save_and_restore_errata_call_frame.1
      R frame 6 pivotRegisters b frameLo (by exact frameHi) bBase fieldFit
    rw [fieldsB] at fieldsU
    have cursorU : wordsAt u.mem frame cursor := atFrame (k:=0) (n:=6) (by simpa using cursorB) rfl
      (fun j _ hi=>fieldFrame j (Or.inl hi))
    have uPrior := ready.stable _ b u bPrior uBase (fun j _ h=>fieldFrame j (by change j < frame+6 ∨ frame+6+6 ≤ j;omega))
    let off:=offset bs job.1
    let n:=width bs job.1
    let group:=(ids.drop off).take n
    have ranksU : wordsAt u.mem (bank+off) group := by
      intro j jb
      have h : off+j < ids.length := by
        change j < ((ids.drop off).take n).length at jb
        simp only [List.length_take,List.length_drop] at jb
        omega
      have sep := ready.bankFrame
      exact (fieldFrame _ (by change bank+off+j < frame+6 ∨ frame+6+6 ≤ bank+off+j;omega)).trans (rankB j jb)
    have u8 : u.mem 8=bank+off := (fieldFrame _ (Or.inl (by omega))).trans fromB
    have u9 : u.mem 9=n := (fieldFrame _ (Or.inl (by omega))).trans (numB.trans widthB)
    have lowFrame (j : ℕ) (lo : j < 128) : u.mem j=b.mem j := fieldFrame j (Or.inl (by omega))
    have uLayout : layout frame logBase table start bank i log.length u :=
      ⟨uBase,(lowFrame 3 (by decide)).trans ((loadFrame 3 (by decide)).trans aLayout.2.1),
        (lowFrame 40 (by decide)).trans ((loadFrame 40 (by decide)).trans aLayout.2.2.1),
        (lowFrame 41 (by decide)).trans ((loadFrame 41 (by decide)).trans aLayout.2.2.2.1),
        (lowFrame 42 (by decide)).trans ((loadFrame 42 (by decide)).trans aLayout.2.2.2.2.1),
        (lowFrame 43 (by decide)).trans ((loadFrame 43 (by decide)).trans aLayout.2.2.2.2.2.1),
        (lowFrame 44 (by decide)).trans ((loadFrame 44 (by decide)).trans aLayout.2.2.2.2.2.2)⟩
    obtain ⟨p,v,pb,runSub,subV,holdV,vi,vo⟩:=ready.subtype u uPrior uLayout
      ((lowFrame 10 (by decide)).trans lowB) ((lowFrame 11 (by decide)).trans countB)
      ((lowFrame 12 (by decide)).trans nodeB) u8 u9 ranksU
    have fieldsV : wordsAt v.mem (frame+6) fields := atFrame fieldsU rfl
      (fun j lo hi=>holdV.2 j (by omega) (by omega))
    have cursorV : wordsAt v.mem frame cursor := atFrame (k:=0) (n:=6) (by simpa using cursorU) rfl
      (fun j lo hi=>holdV.2 j (by omega) (by omega))
    obtain ⟨w,restoreField,fieldsW,wBase,wi,wo,restoreFrame⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=6) (rs:=pivotRegisters) (xs:=fields) frameLo (by exact frameHi)
      holdV.1 rfl (by decide) pivotRoom fieldsBound fieldsV
    have wRegs : w.mem 3=table ∧ w.mem 10=job.1.low ∧ w.mem 11=job.1.count ∧ w.mem 12=job.1.node ∧
          w.mem 42=start ∧ w.mem 43=bank := by simpa [pivotRegisters,fields] using fieldsW
    have subW := ready.stable _ v w subV wBase (fun j lo _=>restoreFrame j lo)
    have cursorW : wordsAt w.mem frame cursor := by
      intro j jb
      exact (restoreFrame _ (by omega)).trans (cursorV j jb)
    obtain ⟨q,y,qb,pivotRun,afterY,holdY,yi,yo⟩:=branch (frame:=frame) (table:=table) (bank:=bank) (ids:=ids)
      ready.shape frameLo frameHi wRegs.2.2.1 (by omega) wBase subW
      (ready.pivotInput w subW wBase wRegs.1 wRegs.2.1 wRegs.2.2.1 wRegs.2.2.2.1 wRegs.2.2.2.2.1 wRegs.2.2.2.2.2)
      ready.pivotType ready.stable
    have cursorY : wordsAt y.mem frame cursor := atFrame (k:=0) (n:=6) (by simpa using cursorW) rfl
      (fun j lo hi=>holdY.2 j (by omega) (by omega))
    obtain ⟨z,restoreRun,cursorZ,zBase,zi,zo,heapZ⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=0) (rs:=cursorRegisters) (xs:=cursor) frameLo (by change frame+0+6 < R;omega)
      holdY.1 rfl (by decide) cursorRoom bounded (by simpa using cursorY)
    have zRegs : z.mem 3=table ∧ z.mem 40=logBase ∧ z.mem 41=i ∧ z.mem 42=start ∧
          z.mem 43=bank ∧ z.mem 44=log.length := by simpa [cursorRegisters,cursor] using cursorZ
    obtain ⟨d,increase,next,di,doo,incrementFrame⟩:=bump (R:=R) (i:=i) z zRegs.2.2.1 (by omega)
    have finalBase := (incrementFrame 63 (by decide)).trans zBase
    refine ⟨6+(c+(6+(p+(6+(q+(6+1)))))),d,by omega,
      .seq saveRun (.seq loadRun (.seq saveField (.seq runSub (.seq restoreField (.seq pivotRun (.seq restoreRun increase)))))),
      ⟨finalBase,(incrementFrame 3 (by decide)).trans zRegs.1,(incrementFrame 40 (by decide)).trans zRegs.2.1,next,
        (incrementFrame 42 (by decide)).trans zRegs.2.2.2.1,(incrementFrame 43 (by decide)).trans zRegs.2.2.2.2.1,
        (incrementFrame 44 (by decide)).trans zRegs.2.2.2.2.2⟩,?_,
      di.trans (zi.trans (yi.trans (wi.trans (vi.trans (ui.trans (bi.trans ai)))))),
      doo.trans (zo.trans (yo.trans (wo.trans (vo.trans (uo.trans (bo.trans ao))))))⟩
    exact ready.stable _ y d afterY finalBase (fun j low _=>(incrementFrame j (by omega)).trans (heapZ j low))
  · intro sub pivot subRoom pivotRoom'
    obtain ⟨saveA,restoreA⟩:=native_save_and_restore_errata_call_frame.2.2 0 cursorRegisters cursorRoom
    obtain ⟨saveB,restoreB⟩:=native_save_and_restore_errata_call_frame.2.2 6 pivotRegisters pivotRoom
    have up : (incr 41).room := by dsimp [incr,Cmd.room,Expr.need];decide
    exact ⟨saveA,native_load_errata_subtree_rank_range.2,saveB,subRoom,restoreB,
      ⟨by decide,⟨native_load_errata_pivot_rank_window.2,pivotRoom'⟩,trivial⟩,restoreA,up⟩
