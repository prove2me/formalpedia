-- Prove2me | solution 1 for DynApproxIdx.Main.native_read_errata_route_record
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:21:53.539243+00:00
-- url     : https://prove2.me/submissions/2df1574f-49b0-4417-9d96-1d519c921600

import Definitions.hex_80.hex_72.Def_DynApproxIdx_Main_NativeErrataRouteRecord
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataRouteRecord DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]
private theorem onReg {R r v : ℕ} {s : NatState} (lo : r < 64) (fit : v < R) (atR : s.mem r=v) :
    (reg r).small R s.mem := ⟨.inl lo,atR.symm ▸ fit⟩

theorem solution : NativeErrataRouteRecord.Spec := by
  constructor
  · intro R base dir count rank s data floor treeFit dirFit rankFit nodeAt rootAt dirAt frameFit record fields
    let dest:=row dir rank
    let f:=s.mem 63
    have destFit : dest+5<R := by unfold dest row;omega
    have destLow : 128 ≤ dest := by unfold dest row;omega
    let a:=s.put 32 f
    let b:=a.put 63 dest
    have save : BEval R (.set 32 (reg 63)) s 1 a := .set ⟨.inl (by decide),frameFit⟩
    have nodeA : a.mem 8=base+4*rank := (updateAway _ _ _ _ (by decide)).trans nodeAt
    have rootA : a.mem 14=base := (updateAway _ _ _ _ (by decide)).trans rootAt
    have dirA : a.mem 15=dir := (updateAway _ _ _ _ (by decide)).trans dirAt
    have pointer : address.eval a.mem=dest := by
      change a.mem 15+5*((a.mem 8-a.mem 14)/4)=dir+5*rank
      rw [nodeA,rootA,dirA,Nat.add_comm base (4*rank),Nat.add_sub_cancel]
      simp
    have setup : BEval R (.set 63 address) a 1 b := by
      change BEval _ _ _ _ (a.put 63 dest)
      rw [←pointer]
      have prior : (reg 8-reg 14 : Expr).small R a.mem :=
        ⟨onReg (by decide) (by omega) nodeA,onReg (by decide) (by omega) rootA⟩
      have right : (5*((reg 8-reg 14)/4) : Expr).small R a.mem :=
        ⟨by change 5<R;omega,prior,by change 4<R;omega⟩
      exact .set ⟨onReg (by decide) (by omega) dirA,right⟩
    have bHeap (i : ℕ) (a₁ : i≠32) (a₂ : i≠63) : b.mem i=s.mem i :=
      (updateAway _ _ _ _ a₂).trans (updateAway _ _ _ _ a₁)
    have input : NativeNumericFormation.wordsAt b.mem dest data.words := by
      intro i hi
      exact (bHeap _ (by omega) (by omega)).trans (record i hi)
    obtain ⟨c,work,values,_,ci,co,heapC⟩:=native_save_and_restore_errata_call_frame.2.1
      R dest 0 slots data.words b destLow (by simp [slots];omega) (updateAt _ _ _)
      (by cases data;rfl) (by decide) (by decide) fields input
    have fHeld : c.mem 32=f := (heapC _ (by decide)).trans
      ((updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _))
    let d:=c.put 63 f
    have restore : BEval R (.set 63 (reg 32)) c 1 d := by
      change BEval _ _ _ _ (c.put 63 f)
      rw [←show (reg 32).eval c.mem=f from fHeld]
      exact .set (onReg (by decide) frameFit fHeld)
    have step : BEval R program s 8 d := .seq (.seq save setup) (.seq work restore)
    refine ⟨d,step,?_,updateAt _ _ _,ci,co,?_⟩
    · obtain ⟨a,b,c,e,g⟩:=data
      simp only [slots,List.map_cons,List.map_nil,Record.words,List.cons.injEq,true_and,and_true]
      exact ⟨(updateAway _ _ _ _ (by decide)).trans (values 0 16 a rfl rfl),
        (updateAway _ _ _ _ (by decide)).trans (values 1 17 b rfl rfl),
        (updateAway _ _ _ _ (by decide)).trans (values 2 18 c rfl rfl),
        (updateAway _ _ _ _ (by decide)).trans (values 3 19 e rfl rfl),
        (updateAway _ _ _ _ (by decide)).trans (values 4 20 g rfl rfl)⟩
    · intro i off
      by_cases last : i=63
      · subst i;exact updateAt _ _ _
      · have no : i ∉ slots := fun h=>off (List.mem_append_left _ h)
        have ne : i≠32 := by intro h;exact off (by simp [h,regs])
        exact (updateAway _ _ _ _ last).trans ((heapC _ no).trans (bHeap _ ne last))
  · dsimp [program,NativeErrataRouteRecord.bind,NativeErrataRouteRecord.address,slots,NativeErrataCallFrame.restore,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
