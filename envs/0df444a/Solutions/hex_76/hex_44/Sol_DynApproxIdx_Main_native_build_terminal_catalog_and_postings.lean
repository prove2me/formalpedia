-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_terminal_catalog_and_postings
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:44:13.883748+00:00
-- url     : https://prove2.me/submissions/8864b1d2-4261-432c-a788-e1afb7ef0918

import Definitions.hex_85.hex_84.Def_DynApproxIdx_Main_NativeBuildTerminalCatalog
import Theorems.hex_81.hex_32.Thm_DynApproxIdx_Main_native_publish_sorted_terminal_catalog
import Theorems.hex_d5.hex_c4.Thm_DynApproxIdx_Main_native_errata_terminal_postings
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation NativeBuildTerminalCatalog
open AnchorTerminalPostings AnchorCartesianRows RangeTableArenas IndexedErrata NativeCatalogLookup
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h

private theorem contentsFrame {base origin side domain : ℕ} {s d : NatState} (h : prefixLists base origin side domain s (fun _=>[]))
    (frame : ∀id,id < domain → d.mem (countCell base (handle origin id side))=s.mem (countCell base (handle origin id side))) :
    prefixLists base origin side domain d (fun _=>[]) := by
  intro id hi
  exact ⟨(frame _ hi).trans (h id hi).1,fun j jh=>False.elim (Nat.not_lt_zero _ jh)⟩

theorem solution : NativeBuildTerminalCatalog.Spec := by
  refine ⟨?_,?_⟩
  · intro back σ base bank origin side domain input dest xs s ready
    obtain ⟨a,step,rows,owners,a59,a38,a39,ui,uo,protect⟩:=native_publish_sorted_terminal_catalog.1 back (cap σ) base bank input dest xs s ready.project
    let u:=a.put 40 side
    have destLo := ready.project.keys.1
    have low (j : ℕ) (h : j < 64) (h38 : j≠38) (h41 : j≠41) (h42 : j≠42) (h43 : j≠43) : a.mem j=s.mem j := by
      refine protect j h38 h41 h42 h43 ⟨.inl (by omega),?_⟩
      intro i hi;unfold axis cell;omega
    have a36 : a.mem 36=side := (low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.regSide
    have mid : BEval (cap σ) setSide a 1 u := setVal a (atReg a (by decide) ready.sideFit a36) a36
    have u59 : u.mem 59=base := (keep _ _ _ _ (by decide)).trans a59
    have u49 : u.mem 49=origin := (keep _ _ _ _ (by decide)).trans ((low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.regOrigin)
    have u40 : u.mem 40=side := by simp [u,NatState.put]
    have u38 : u.mem 38=bank := (keep _ _ _ _ (by decide)).trans a38
    have u39 : u.mem 39=xs.length := (keep _ _ _ _ (by decide)).trans a39
    have inputBound : xs.length < cap σ := by have z:=ready.project.refs.2;omega
    have initial : prefixLists base origin side domain u (fun _=>[]) := contentsFrame ready.empty (fun i hi=>by
      have a : 128 ≤ countCell base (handle origin i side) := by unfold countCell cell;omega
      exact (keep _ _ _ _ (by omega)).trans (protect _ (by omega) (by omega) (by omega) (by omega) (ready.counts _ hi)))
    let es:=abstractEntries back xs
    have len : es.length=xs.length := by simp [es,abstractEntries]
    have ownersEq : es.map Prod.fst=xs.map NativePublishTerminalCatalog.Entry.owner := by simp [es,abstractEntries,List.map_map,Function.comp_def]
    have ok : ∀e∈es,e.1 < domain := by
      intro e he
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp he
      exact ready.within x hx
    have bankData : catalog u base bank (es.map Prod.fst) := by
      rw [ownersEq]
      intro i hi
      have lo : 128 ≤ axis base bank i := by unfold axis cell;omega
      exact (keep _ _ _ _ (by omega)).trans (owners i hi)
    obtain ⟨d,run,posts,done,di,doo,frame,_⟩:=native_errata_terminal_postings es base origin side domain bank σ u initial bankData ok
      u59 u49 u40 u38 (u39.trans len.symm) (len ▸ inputBound) ready.project.arena ready.originFit ready.sideFit ready.domainFit ready.project.bankFit
      (fun i hi=>(ready.handles i hi).1) (fun i hi=>(ready.handles i hi).2)
    have natural : BEval (cap σ) program s ((7*xs.length+3)+(1+(7*es.length+2))) d := .seq step (.seq mid run)
    have time : (7*xs.length+3)+(1+(7*es.length+2))=14*xs.length+6 := by omega
    refine ⟨d,time ▸ natural,?_,posts,done.trans len,di.trans ui,doo.trans uo,?_⟩
    · intro i x hx
      have q : i < xs.length := by
        have index := (List.getElem?_eq_some_iff.mp hx).choose
        simpa using index
      obtain ⟨r0,r1⟩:=rows i x hx
      refine ⟨?_,?_⟩
      · exact (frame _ (by omega) (by omega) (by omega) (by omega) (ready.rows _ (by omega) (by omega))).trans
          ((keep _ _ _ _ (by omega)).trans r0)
      · exact (frame _ (by omega) (by omega) (by omega) (by omega) (ready.rows _ (by omega) (by omega))).trans
          ((keep _ _ _ _ (by omega)).trans r1)
    · intro j r38 r40 r41 r42 r43 r44 stay other
      exact (frame j r41 r42 r43 r44 other).trans ((keep _ _ _ _ r40).trans (protect j r38 r41 r42 r43 stay))
  · have room := native_publish_sorted_terminal_catalog.2
    refine ⟨room,?_,?_⟩
    · dsimp [setSide,Cmd.room,Expr.need];decide
    · dsimp [ingest,ingestRow,push,countPtr,entryPtr,physical,cmds,incr,Cmd.room,Expr.need]
      norm_num
