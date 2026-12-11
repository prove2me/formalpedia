-- Prove2me | solution 1 for DynApproxIdx.Main.native_project_errata_handle_references
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:15.85478+00:00
-- url     : https://prove2.me/submissions/714ae81a-a01c-4025-adc7-040124435790

import Definitions.hex_13.hex_0d.Def_DynApproxIdx_Main_NativeErrataProjectHandle
import Theorems.hex_eb.hex_92.Thm_DynApproxIdx_Main_native_project_sorted_errata_tags

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataProjectHandle DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem loadParent {R frame parent : ℕ} (s : NatState) (lo : 128 ≤ frame) (hi : frame+13 < R)
    (ptr : s.mem 63=frame) (hit : s.mem (frame+13)=parent) (fit : parent < R) :
    val R s (.load (NativeErrataCallFrame.address 13)) parent := by
  have addr : (NativeErrataCallFrame.address 13).eval s.mem=frame+13 := by change s.mem 63+13=_;rw [ptr]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((NativeErrataCallFrame.address 13).eval s.mem)=parent
    exact (congrArg s.mem addr).trans hit
  · exact ⟨(regVal s 63 frame (by decide) ptr (by omega)).2,by change 13 < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem prep {R frame parent rank dest count : ℕ} (s : NatState)
    (bounds : 128 ≤ frame ∧ frame+13 < R) (regs : s.mem 63=frame ∧ s.mem 8=rank ∧ s.mem 60=dest ∧ s.mem 9=count)
    (hit : s.mem (frame+13)=parent) (fit : parent < R ∧ rank < R ∧ dest < R ∧ count < R) :
    ∃ d,BEval R prepare s 4 d ∧ Ready parent rank dest count d ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → d.mem j=s.mem j := by
  let a:=s.put 16 parent
  let b:=a.put 17 rank
  let c:=b.put 18 dest
  let d:=c.put 1 count
  have first : BEval R (.set 16 (.load (NativeErrataCallFrame.address 13))) s 1 a :=
    putValue (loadParent s bounds.1 bounds.2 regs.1 hit fit.1)
  have next : BEval R (.set 17 (reg 8)) a 1 b :=
    putValue (regVal a 8 _ (by decide) (by simpa [a,NatState.put] using regs.2.1) fit.2.1)
  have third : BEval R (.set 18 (reg 60)) b 1 c :=
    putValue (regVal b 60 _ (by decide) (by simpa [b,a,NatState.put] using regs.2.2.1) fit.2.2.1)
  have fourth : BEval R (.set 1 (reg 9)) c 1 d :=
    putValue (regVal c 9 _ (by decide) (by simpa [c,b,a,NatState.put] using regs.2.2.2) fit.2.2.2)
  refine ⟨d,.seq first (.seq next (.seq third (.seq fourth (.skip _)))),by simp [Ready,d,c,b,a,NatState.put],
    by simpa [d,c,b,a,NatState.put] using regs.1,rfl,rfl,?_⟩
  intro j hj
  simp [d,c,b,a,NatState.put,Function.update_of_ne (by omega : j≠1),Function.update_of_ne (by omega : j≠18),
    Function.update_of_ne (by omega : j≠17),Function.update_of_ne (by omega : j≠16)]

theorem solution : NativeErrataProjectHandle.Spec := by
  constructor
  · intro R frame parent rank dest rows ids s input
    obtain ⟨u,start,regs,base,ui,uo,preserve⟩:=prep s input.frameBounds input.regs input.content input.fit
    have project:=input.decode u regs preserve
    obtain ⟨a,d,ab,run,values,_,di,doo,_,heap⟩:=native_project_sorted_errata_tags.1
      R parent rank dest rows ids u project
    have baseD : d.mem 63=frame := (heap _ (by decide) (Or.inl (by have := project.destLow;omega))).trans base
    exact ⟨4+a,d,by omega,.seq start run,values,baseD,di.trans ui,doo.trans uo,
      fun j low off=>(heap j (by omega) off).trans (preserve j low)⟩
  · have fits : prepare.room := by dsimp [prepare,Cmd.room,Expr.need,NativeErrataCallFrame.address,cmds];decide
    exact ⟨fits,native_project_sorted_errata_tags.2⟩
