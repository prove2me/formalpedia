-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_query_terminal
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:49:45.934982+00:00
-- url     : https://prove2.me/submissions/9c858e26-8e76-4b8d-b188-3eb1d27fd67c

import Definitions.hex_9e.hex_a8.Def_DynApproxIdx_Main_NativeMeasuredQueryTerminal
import Theorems.hex_79.hex_c7.Thm_DynApproxIdx_Main_native_publish_query_terminal_identifier
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynBrooks RangeTree.RAM
open NativeMeasuredQueryTerminal
open NativeMeasuredQueryPublication (flags)
open NumericParsePass (Item pack spells)
open NativeReplacementTree (build entry namedRows)
open NativeFaithfulExtend (vocDec vocName)
open NativePublishQueryTerminal (cell)
open SignatureArena (observe optionPlaced)
open FixedScaleQueryArena (frame directory limit)
open FixedScaleController (rowAddress)
open MeasuredSequence OrderedNameTable
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
private def lastEntry (xs : List OrderedNameTable.Entry) : Measure := xs.getLast?.map (fun x=>digits x.1)

private theorem listSplice (old replacement : Table) (i n : ℕ) (sound : Sound orderOps old) (rep : Sound orderOps replacement) :
    Sound orderOps (splice orderOps old i n replacement) ∧
    MeasuredSequence.flatten (splice orderOps old i n replacement)=
      (MeasuredSequence.flatten old).take i++MeasuredSequence.flatten replacement++((MeasuredSequence.flatten old).drop i).drop n := by
  apply (measured_sequence_splice _ _ orderOps lastEntry (by intro x;rfl) ?_).1 _ _ _ _ sound rep
  intro xs ys
  simp only [lastEntry,List.getLast?_append,orderOps]
  cases ys.getLast? <;> rfl

private theorem extractIds (t : Table) (rs : List Item) (width : ℕ→ℕ) (side : ℕ→Bool) :
    let x:=splice orderOps none 0 0 (build width side (namedRows t rs))
    (flatten x).map Prod.snd=(pack t rs).1 ∧ (pack t rs).1.length=rs.length := by
  obtain ⟨sound,rows,unused⟩:=native_faithful_built_rows .runs (fun _=>.letter 0) (fun _=>0)
    width side (namedRows t rs)
  dsimp only
  rw [(listSplice none _ 0 0 (by simp [Sound]) sound).2,rows]
  clear sound rows unused
  simp [flatten,List.map_map]
  induction rs generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨first,last⟩:=ih (NumericParsePass.put t r).2
    simp only [namedRows,pack,List.map_cons,List.length_cons,first,last]
    exact ⟨rfl,trivial⟩

private theorem positive (t : Node) : 0 < t.contents.length := by
  induction t <;> simp only [Tree.contents,List.length_append,List.length_cons] <;> omega

private theorem terminal (R B top root : ℕ) (u s : NatState) (x : Table) (ids : List ℕ)
    (room : top < R) (reg : u.mem 54=root) (heap : optionPlaced B R top u 54 x)
    (packed : (flatten x).map Prod.snd=ids) (short : ids.length≤1)
    (pres : ∀j,128 ≤ j → j < top → s.mem j=u.mem j) :
    root<R ∧ (root=0 ↔ ids=[]) ∧
    ∀id∈ids,128 ≤ root ∧ root+1<R ∧ s.mem (root+1)=id ∧ id+1<R := by
  subst root ids
  cases x with
  | none =>
    have zero : u.mem 54=0:=heap
    simp [flatten,zero]
    omega
  | some t =>
    rw [show flatten (some t)=t.contents by simp [flatten]] at short ⊢
    rw [List.length_map] at short
    cases t with
    | two _ _ _ a b =>
      simp only [Tree.contents,List.length_append] at short
      have := positive a
      have := positive b
      omega
    | three _ _ _ a b c =>
      simp only [Tree.contents,List.length_append] at short
      have := positive a
      have := positive b
      omega
    | leaf e m =>
      have lo : 128 ≤ u.mem 54:=heap.1
      have hi : u.mem 54+13≤top:=heap.2.1
      have key : u.mem (u.mem 54+1)=e.2:=heap.2.2.1 1
      have bound : e.2+1<R:=heap.2.2.2.2
      have stored := (pres _ (by omega) (by omega)).trans key
      simp only [Tree.contents,List.map_cons,List.map_nil,List.mem_singleton]
      refine ⟨by omega,by simp;omega,?_⟩
      intro id eq
      subst id
      exact ⟨lo,by omega,stored,bound⟩

private theorem decode (V : List ParseSymbol) (ids : List ℕ) (xs : List ParseSymbol)
    (fresh : V.Nodup) (ok : spells V ids xs) :
    ids.map (vocDec V)=xs ∧ ∀i∈ids,vocName V (vocDec V i)=i := by
  induction ok with
  | nil => simp
  | @cons i x is xs get rest ih =>
    have val := List.getElem?_eq_some_iff.mp get
    have read : vocDec V i=x := by simp [vocDec,get]
    have name : vocName V x=i := by
      rw [←val.2]
      exact List.Nodup.idxOf_getElem fresh _ val.1
    refine ⟨by simp only [List.map_cons,read,ih.1],?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|inTail
    · rw [read,name]
    · exact ih.2 j inTail

theorem solution : NativeMeasuredQueryTerminal.Spec := by
  intro R w U H N q mode η c d names nodes root done V s floor room result
    rate dir idx high keep short
  obtain ⟨_,_,model,spell,_,measured,reg54,_,_,_,_,published,reg62,reg63,reg6,_⟩:=result
  have large : 9*U ≤ limit U H := by unfold limit;omega
  have count : H ≤ limit U H := by
    have h : H ≤ (96+2*H)*U := (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
    unfold limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
    omega
  have ranges : 128 ≤ frame U H ∧ frame U H+30<R ∧ 128 ≤ rowAddress (directory U H) H ∧
      rowAddress (directory U H) H+1 < frame U H ∧ limit U H < frame U H := by
    unfold frame rowAddress directory
    omega
  rw [dir,idx] at published reg62
  let addr := rowAddress (directory U H) H
  have mem0 : (observe d).mem addr=root := published 0
  have mem1 : (observe d).mem (addr+1)=(q.rows mode).length := published 1
  have r : s.mem addr=root := (keep.2.2 _ ranges.2.2.1 (by omega)).trans mem0
  have pop : s.mem (addr+1)=(q.rows mode).length :=
    (keep.2.2 _ (by omega) ranges.2.2.2.1).trans mem1
  have room' : q.top+names+nodes ≤ limit U H:=reg6.symm.trans_le high
  obtain ⟨ids,length⟩:=extractIds q.table (q.rows mode) q.width (flags q mode η c)
  have last : (pack q.table (q.rows mode)).1.length≤1 :=
    (length.trans pop.symm).trans_le short
  have heap:=measured.2.1
  rw [rate] at heap
  obtain ⟨bound,zero,stored⟩:=terminal R q.arena.B (q.top+names+nodes) root (observe d) s _ _
    (by omega) reg54 heap ids last (fun i lo hi=>keep.2.2 i lo (by omega))
  obtain ⟨v,run,code,input,output,kept⟩:=native_publish_query_terminal_identifier.1 R
    (frame U H) addr root _ s
    ⟨⟨ranges.1,ranges.2.1,ranges.2.2.1,by unfold addr;omega,bound⟩,
      ⟨keep.2.1.trans reg63,keep.1.trans reg62,r⟩,last,zero,stored⟩
  obtain ⟨word,key⟩:=decode _ _ _ model.2.1 spell
  exact ⟨v,run,⟨_,last,code,word,fun i hi=>⟨key i hi,(stored i hi).2.2.2⟩⟩,input,output,kept⟩
