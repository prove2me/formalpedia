-- Prove2me | solution 1 for DynApproxIdx.Main.native_select_errata_terminal_destination
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:33.710627+00:00
-- url     : https://prove2.me/submissions/02926efa-e2a0-427e-a3b2-a67f3c2121e6

import Definitions.hex_a7.hex_86.Def_DynApproxIdx_Main_NativeErrataTerminalDestination

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTerminalDestination DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataCallFrame (address)

private theorem store {R frame dst v : ℕ} {s : NatState} {e : Expr}
    (floor : 128 ≤ frame) (dstFit : frame+dst<R) (ptr : s.mem 63=frame)
    (value : e.eval s.mem=v) (size : e.small R s.mem) :
    ∃ d,BEval R (.store (address dst) e) s 1 d ∧ d.mem (frame+dst)=v ∧ d.mem 63=frame ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠frame+dst → d.mem j=s.mem j := by
  let d:=s.put (frame+dst) v
  have addrEq : (address dst).eval s.mem=frame+dst := by change s.mem 63+dst=_;rw [ptr]
  have addrSmall : (address dst).small R s.mem := by
    exact ⟨⟨Or.inl (by decide),ptr.symm ▸ (by omega : frame<R)⟩,by change dst<R;omega⟩
  have low : 128 ≤ (address dst).eval s.mem := by rw [addrEq];omega
  have run : BEval R (.store (address dst) e) s 1 d := by
    change BEval R (.store (address dst) e) s 1 (s.put (frame+dst) v)
    rw [←addrEq,←value]
    exact .store addrSmall (Or.inr low) size
  have same (j : ℕ) (apart : j≠frame+dst) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne apart]
  exact ⟨d,run,by simp [d,NatState.put],(same 63 (by omega)).trans ptr,rfl,rfl,same⟩

private theorem load {R frame offset val : ℕ} {s : NatState} (floor : 128 ≤ frame) (fit : frame+offset<R)
    (ptr : s.mem 63=frame) (stored : s.mem (frame+offset)=val) (size : val<R) :
    (Expr.load (address offset)).eval s.mem=val ∧ (Expr.load (address offset)).small R s.mem := by
  have addrEq : (address offset).eval s.mem=frame+offset := by change s.mem 63+offset=_;rw [ptr]
  have addrSmall : (address offset).small R s.mem :=
    ⟨⟨Or.inl (by decide),ptr.symm ▸ (by omega : frame<R)⟩,by change offset<R;omega⟩
  refine ⟨?_,addrSmall,?_⟩
  · change s.mem ((address offset).eval s.mem)=_
    rwa [addrEq]
  · rw [addrEq,stored]
    exact ⟨Or.inr (by omega),size⟩

theorem solution : NativeErrataTerminalDestination.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R frame base count s floor fit out ptr bAt nAt
    have working := load (R:=R) (offset:=105) floor (by omega) ptr bAt (by omega : base<R)
    have cursor := load (R:=R) (offset:=24) floor (by omega) ptr nAt (by omega : count<R)
    have valueAt : value.eval s.mem=base+2*count := by
      change (Expr.load (address 105)).eval s.mem+2*(Expr.load (address 24)).eval s.mem=_
      rw [working.1,cursor.1]
    have checked : value.small R s.mem := ⟨working.2,by change 2<R;omega,cursor.2⟩
    exact store (dst:=29) floor (by omega) ptr valueAt checked
  · intro R frame base s floor fit out ptr bAt
    have working := load (R:=R) (offset:=105) floor (by omega) ptr bAt out
    exact store (dst:=29) floor (by omega) ptr working.1 working.2
  · dsimp [select,value,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
  · dsimp [restore,NativeErrataSuffixHeader.copy,NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
