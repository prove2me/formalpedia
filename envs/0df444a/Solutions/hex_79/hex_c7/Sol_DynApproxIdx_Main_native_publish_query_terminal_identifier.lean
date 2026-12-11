-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_query_terminal_identifier
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:15:59.061119+00:00
-- url     : https://prove2.me/submissions/40e50cb3-099d-4b5b-bbb6-ec916a9386c4

import Definitions.hex_c4.hex_00.Def_DynApproxIdx_Main_NativePublishQueryTerminal

open DynApproxIdx.Main DynApproxIdx.Main.NativePublishQueryTerminal DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativePublishTerminalParse (codeOf)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

theorem solution : NativePublishQueryTerminal.Spec := by
  constructor
  · intro R f row root ids s valid
    obtain ⟨floor,fFit,rowFloor,rowFit,rootFit⟩:=valid.range
    obtain ⟨fAt,rowAt,rootAt⟩:=valid.fields
    obtain ⟨maxSize,empty,symbol⟩:=valid.terminal
    let a:=s.put 50 root
    have readEval : BEval R readRoot s 1 a := by
      change BEval _ (.set 50 (.load (reg 62))) s 1 (s.put 50 root)
      have val : (Expr.load (reg 62)).eval s.mem=root := by change s.mem (s.mem 62)=root;rw [rowAt,rootAt]
      rw [←val]
      refine .set ⟨⟨.inl (by decide),rowAt.symm ▸ rowFit⟩,?_⟩
      change Outside 64 (s.mem 62) ∧ s.mem (s.mem 62)<R
      rw [rowAt,rootAt]
      exact ⟨.inr rowFloor,rootFit⟩
    have fA : a.mem 63=f := (updateAway _ _ _ _ (by decide)).trans fAt
    have rootA : a.mem 50=root := updateAt _ _ _
    have address : target.eval a.mem=cell f := by change a.mem 63+29=f+29;rw [fA]
    have addrFits : target.small R a.mem :=
      ⟨⟨.inl (by decide),fA.symm ▸ (by omega : f<R)⟩,by change 29<R;omega⟩
    have addrHeap : Outside 64 (target.eval a.mem) := by
      rw [address]
      exact .inr (by unfold cell;omega)
    have guard : (Expr.lit 0).small R a.mem ∧ (reg 50).small R a.mem :=
      ⟨by change 0<R;omega,⟨.inl (by decide),rootA.symm ▸ rootFit⟩⟩
    let d:=a.put (cell f) (codeOf ids)
    have stamp : BEval R writeCode a 2 d := by
      cases ids with
      | nil =>
        have root0 : root=0 := empty.mpr rfl
        have no : (reg 50).eval a.mem ≤ (Expr.lit 0).eval a.mem := by change a.mem 50≤0;omega
        have clear : BEval R (.store target 0) a 1 d := by
          change BEval _ _ _ _ (a.put (cell f) 0)
          rw [←address]
          exact .store addrFits addrHeap (by change 0<R;omega)
        exact .no guard no clear
      | cons id ids =>
        obtain ⟨rootLo,_,idAt,idFit⟩:=symbol id (by simp)
        have yes : (Expr.lit 0).eval a.mem < (reg 50).eval a.mem := by change 0<a.mem 50;omega
        let e := Expr.load (reg 50+1)+1
        have inside : (reg 50+1 : Expr).eval a.mem=root+1 := by change a.mem 50+1=root+1;rw [rootA]
        have value : e.eval a.mem=codeOf (id::ids) := by
          change a.mem ((reg 50+1 : Expr).eval a.mem)+1=id+1
          rw [inside,updateAway _ _ _ _ (by omega),idAt]
        have write : BEval R (.store target e) a 1 d := by
          change BEval _ _ _ _ (a.put (cell f) (codeOf (id::ids)))
          rw [←value,←address]
          refine .store addrFits addrHeap ⟨⟨⟨guard.2,by change 1<R;omega⟩,?_,?_⟩,by change 1<R;omega⟩
          · rw [inside];exact .inr (by omega)
          · change a.mem ((reg 50+1 : Expr).eval a.mem)<R
            rw [inside,updateAway _ _ _ _ (by omega),idAt]
            omega
        exact .yes guard yes write
    exact ⟨d,.seq readEval stamp,updateAt _ _ _,rfl,rfl,fun i h g=>
      (updateAway _ _ _ _ g).trans (updateAway _ _ _ _ h)⟩
  · dsimp [program,readRoot,writeCode,target,Cmd.room,Expr.need]
    decide
