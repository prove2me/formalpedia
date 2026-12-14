-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_query_answer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:53:21.278409+00:00
-- url     : https://prove2.me/submissions/0260302f-a2ff-4c4f-8b31-2ed1bc0752da

import Definitions.hex_cc.hex_01.Def_DynApproxIdx_Main_NativeMeasuredQueryAnswer
import Theorems.hex_8e.hex_db.Thm_DynApproxIdx_Main_native_measured_query_terminal
import Theorems.hex_6c.hex_dc.Thm_DynApproxIdx_Main_native_measured_query_directory
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame
import Theorems.hex_89.hex_09.Thm_DynApproxIdx_Main_native_finish_window_query
import Theorems.hex_79.hex_c7.Thm_DynApproxIdx_Main_native_publish_query_terminal_identifier
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main DynBrooks RangeTree.RAM
open NativeMeasuredQueryAnswer
open NativeFaithfulExtend (vocName vocDec)
open NativeMeasuredQueryDirectory (EndRow QueryRow tree layer)
open NativeLiteralSliceEqual (Round)
open FixedScaleQueryArena (frame directory limit journal companion arena)
open FixedScaleController (header rowAddress PassRow)
open NativePublishQueryTerminal (cell)
open SignatureArena (observe)
open NativeFinishWindowQuery (cleared)
open MeasuredSpliceCompanion (base)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem floorLimit {U H : ℕ} (floor : 256 ≤ U) : 9*U ≤ limit U H ∧ H ≤ limit U H := by
  have h : H ≤ (96+2*H)*U := (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
  omega

private theorem moveRow {R U H j : ℕ} {op : FragmentPass} {name : ParseSymbol → ℕ}
    {inv : ℕ → ParseSymbol} {xs : List ParseSymbol} {s v : NatState}
    (scale : 256 ≤ U) (low : j<H) (q : QueryRow R U H j op name inv xs s)
    (keep : ∀i,128 ≤ i → i < frame U H → v.mem i=s.mem i) :
    QueryRow R U H j op name inv xs v := by
  obtain ⟨floor,count⟩:=floorLimit (H:=H) scale
  obtain ⟨B,depth,lo,n,side,x,done,u,fit,room,result,faith,word,row,memory⟩:=q
  refine ⟨B,depth,lo,n,side,x,done,u,fit,room,result,faith,word,?_,?_⟩
  · intro i
    exact (keep _ (by unfold rowAddress directory;omega)
      (by unfold rowAddress directory frame;omega)).trans (row i)
  · intro p hp
    obtain ⟨t,hp',_⟩:=result.2.2.2.1.1 p hp
    have bounds : 128 ≤ p ∧ p+13 ≤ lo+n := by cases t <;> exact ⟨hp'.1,hp'.2.1⟩
    change lo+n ≤ limit U H at room
    obtain ⟨left,right,context⟩:=memory p hp
    refine ⟨(keep _ (by omega) (by unfold frame;omega)).trans left,
      (keep _ (by omega) (by unfold frame;omega)).trans right,?_⟩
    intro i hi
    have band : 2*limit U H ≤ companion U H (NativeParseInfo.kind op) ∧
        companion U H (NativeParseInfo.kind op) ≤ 36*limit U H := by
      cases NativeParseInfo.kind op <;> simp only [companion] <;> omega
    exact (keep _ (by simp only [arena,base];omega)
      (by simp only [arena,base,frame];omega)).trans (context i hi)

private theorem publish (R U H : ℕ) (V : List ParseSymbol) (P T : List ℕ) (s : NatState)
    (floor : 256 ≤ U) (room : 82*limit U H+32<R)
    (short : s.mem (rowAddress (directory U H) H+1)≤1) (levels : Levels R U H V P T s) :
    ∃ (rs : List Round) (v : NatState), BEval R NativePublishQueryTerminal.program s 3 v ∧
      v.input=s.input ∧ v.output=s.output ∧
      (∀i,i≠50 → i≠cell (frame U H) → v.mem i=s.mem i) ∧ v.mem 63=frame U H ∧
      rs.length=H ∧ NativeLiteralSliceEqual.Directory R (NativeFixedScaleWindowQuery.space U H)
        (cell (frame U H)) NativePublishTerminalParse.terminal (vocName V) (vocDec V)
        v.mem (directory U H) FixedScaleController.directory
        (P.map ParseSymbol.letter) (T.map ParseSymbol.letter) rs := by
  obtain ⟨B,top,ops,rows,xs,done,hi,high,image,text,query,ending,last⟩:=levels
  obtain ⟨w,N,q,mode,η,c,d,names,nodes,root,placed,result,rate,dir,idx,limitD,preserved,value⟩:=last
  obtain ⟨v,run,finalRow,vi,vo,kept⟩:=native_measured_query_terminal R w U H N q mode η c d
    names nodes root placed V s floor room result rate dir idx limitD preserved short
  rw [value] at finalRow
  have huge := (floorLimit (H:=H) floor).1
  have far : 100*U < frame U H := by unfold frame;omega
  have safe (i : ℕ) (l : 128 ≤ i) (h : i < frame U H) : v.mem i=s.mem i :=
    kept i (by omega) (by unfold cell;omega)
  have f : v.mem 63=frame U H := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,reg63,_⟩:=result
    exact (kept 63 (by decide) (by unfold cell;omega)).trans (preserved.2.1.trans reg63)
  have image' := native_parse_levels_frame ops _ _ _ _ _ rows xs done _ _ s v image high
    (fun i l h=>safe _ (by unfold FixedScaleController.directory at l;omega) (by omega))
    (by
      intro j hj p hp i ii
      apply safe
      all_goals
        unfold NativeParseLevels.arenaAt at hp ⊢
        cases e : NativeParseInfo.kind (ops j) <;>
          simp only [e,NativeParseLevelsInit.arenas,base] at hp ⊢ <;> omega)
  have ending' : EndRow R NativePublishTerminalParse.terminal (vocName V) (vocDec V) (layer ops T H) v := by
    obtain ⟨ids,short,read,meaning,valid⟩:=ending
    exact ⟨ids,short,(safe _ (by decide) (by change 134<frame U H;omega)).trans read,meaning,valid⟩
  obtain ⟨rs,height,parse⟩:=native_measured_query_directory R U H B top (vocName V) (vocDec V) ops rows xs
    done P T v ⟨floor,image',text,fun j hj=>moveRow floor hj (query j hj) safe,finalRow,ending'⟩
  exact ⟨rs,v,run,vi,vo,kept,f,height,parse⟩

theorem solution : NativeMeasuredQueryAnswer.Spec := by
  have enough : program.room := ⟨native_publish_query_terminal_identifier.2,native_finish_window_query.2.1⟩
  refine ⟨enough,?_⟩
  intro σ w U H k hi xs V P T κ s ready wide R η pc c entry code start
  obtain ⟨floor,room⟩:=ready.arena
  obtain ⟨rs,v,step1,vi,vo,keep,reg63,height,parse⟩:=publish _ U H V P T s floor room ready.terminal ready.levels
  have huge := (floorLimit (H:=H) floor).1
  have far : limit U H+200 < frame U H := by unfold frame;omega
  have keepLow (j : ℕ) (different : j≠50) (low : j < frame U H) : v.mem j=s.mem j :=
    keep j different (by unfold cell;omega)
  have journal' : NativeFinishWindowQuery.Journal U H hi xs v := by
    have old:=ready.log
    refine ⟨old.arena,old.room,
      ⟨(keepLow _ (by decide) (by change 135<frame U H;omega)).trans old.fields.1,
        (keep _ (by omega) (by unfold cell;omega)).trans old.fields.2⟩,?_,old.entries⟩
    intro i lt
    have large : 128 ≤ journal U H := by unfold journal;omega
    have small : journal U H+xs.length ≤ limit U H := old.room.trans (old.arena.1.trans old.arena.2)
    exact (keepLow _ (by omega) (by omega)).trans (old.data _ lt)
  have prepared : NativeFinishWindowQuery.Input (cap σ) U H k hi xs (vocName V) (vocDec V) P T rs κ v := by
    refine ⟨⟨ready.arena,ready.sizes,ready.paths,height,reg63,?_,?_,parse⟩,
      (keepLow 6 (by decide) (by omega)).trans ready.cursor,journal'⟩
    · exact ⟨(keepLow _ (by decide) (by change 128<frame U H;omega)).trans ready.head.1,
        (keepLow _ (by decide) (by change 131<frame U H;omega)).trans ready.head.2.1,
        (keepLow _ (by decide) (by change 133<frame U H;omega)).trans ready.head.2.2⟩
    · exact ⟨(keepLow _ (by decide) (by change 155<frame U H;omega)).trans ready.saved.1,
        (keepLow _ (by decide) (by change 156<frame U H;omega)).trans ready.saved.2⟩
  obtain ⟨i,d,out,bound,step2,answer,di,doo,heap⟩:=native_finish_window_query.1
    _ U H k hi xs (vocName V) (vocDec V) P T rs κ v prepared
  have trace : BEval (cap σ) program s (3+i) d:=.seq step1 step2
  obtain ⟨cost,cb,pcEnd,matched,early,peak⟩:=native_command_link program
    enough σ w wide s d (3+i) trace R η pc c entry code start
  refine ⟨rs,cost,out,height,cb.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left bound 3)),answer,pcEnd,
    matched.input.trans (di.trans (vi.trans start.input.symm)),matched.output.trans ?_,?_,
    fun i hi'=>(early i hi').2.2,peak⟩
  · rw [doo,vo,← start.output];rfl
  · intro j low
    refine ⟨?_,?_⟩
    · intro touched
      apply BitVec.eq_of_toNat_eq
      exact (matched.mem j (Or.inr low)).trans (((heap j low).1 touched).trans (by simp))
    · intro away diff
      apply BitVec.eq_of_toNat_eq
      exact (matched.mem j (Or.inr low)).trans (((heap j low).2 away).trans
        ((keep j (by omega) diff).trans (start.mem j (Or.inr low)).symm))
