-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_errata_terminal_task
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:55:28.700909+00:00
-- url     : https://prove2.me/submissions/66db9438-a596-413f-8239-624e2e7f649f

import Definitions.hex_54.hex_63.Def_DynApproxIdx_Main_NativeErrataTerminalTask
import Theorems.hex_97.hex_6d.Thm_DynApproxIdx_Main_native_select_errata_terminal_destination
import Theorems.hex_dd.hex_b7.Thm_DynApproxIdx_Main_native_copy_errata_sorted_leaf_input
import Theorems.hex_c6.hex_47.Thm_DynApproxIdx_Main_native_install_errata_leaf_task
import Theorems.hex_c1.hex_46.Thm_DynApproxIdx_Main_native_install_errata_sorted_leaf_task

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTerminalTask DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataTaskStackIO (layout)
open DynApproxIdx.Main.NativeErrataTerminalDestination (select restore)
set_option maxHeartbeats 1500000

private theorem restoreBase {R frame base stack top : ℕ} (u : NatState) (floor : 128 ≤ frame) (fit : frame+106<R)
    (baseFit : base<R) (regs : layout stack top frame u) (atBase : u.mem (frame+105)=base) :
    ∃ d,BEval R restore u 1 d ∧ layout stack top frame d ∧ d.mem (frame+29)=base ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀j,j≠frame+29 → d.mem j=u.mem j := by
  obtain ⟨d,run,word,d63,di,doo,heap⟩:=native_select_errata_terminal_destination.2.1 R frame base u floor fit baseFit regs.2.2 atBase
  exact ⟨d,run,⟨(heap 59 (by omega)).trans regs.1,(heap 61 (by omega)).trans regs.2.1,d63⟩,word,di,doo,heap⟩

private theorem selectDestination {R frame base dest : ℕ} {prior : List ErrataBuckets.Entry} {s : NatState}
    (ready : CursorInput R frame base dest prior s) :
    ∃ u,BEval R select s 1 u ∧ u.mem (frame+29)=dest ∧ u.mem 63=frame ∧ u.input=s.input ∧ u.output=s.output ∧
      ∀j,j≠frame+29 → u.mem j=s.mem j := by
  obtain ⟨floor,fit,out⟩:=ready.limits
  rw [ready.destination]
  exact native_select_errata_terminal_destination.1 R frame base prior.length s floor fit out ready.frameReg ready.bases.1 ready.bases.2

theorem solution : NativeErrataTerminalTask.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro back R frame stack top input root a prior xs O s ready
    obtain ⟨u,pick,dest,u63,ui,uo,heapU⟩:=selectDestination ready.cursor
    obtain ⟨v,leaf,layoutV,rows,posts,position,vi,vo,heapV⟩:=
      native_install_errata_leaf_task.1 back R frame stack top input a prior xs u (ready.input u dest u63 heapU)
    have h := ready.cursor
    obtain ⟨floor,fit,out⟩:=h.limits
    have rootV : v.mem (frame+105)=root := (ready.baseKept u v heapV).trans ((heapU _ (by omega)).trans h.bases.1)
    obtain ⟨d,finish,layoutD,restored,di,doo,heapD⟩:=restoreBase (R:=R) v floor fit (by omega) layoutV rootV
    have duration : BEval R raw s (1+((14*xs.length+20)+1)) d := .seq pick (.seq leaf finish)
    exact ⟨d,by simpa only [show 1+((14*xs.length+20)+1)=14*xs.length+22 by omega] using duration,
      layoutD,ready.final v d ⟨layoutV,rows,posts,position⟩ restored heapD,di.trans (vi.trans ui),doo.trans (vo.trans uo)⟩
  · intro back σ frame stack top input src dst root m a prior refs decode O s ready
    obtain ⟨t,copy,lt,srcT,countT,refsT,_,args,ti,to_,heapT⟩:=native_copy_errata_sorted_leaf_input.1 (cap σ) frame m.g
      src dst input stack top refs s ready.copy
    have start := ready.cursor t lt srcT countT refsT heapT
    obtain ⟨u,pick,dest,u63,ui,uo,heapU⟩:=selectDestination start
    obtain ⟨b,v,out,bb,leaf,layoutV,sortedOrder,abstract,rows,posts,position,vi,vo,heapV⟩:=
      native_install_errata_sorted_leaf_task.1 back σ frame stack top src dst m a prior refs decode u
        (ready.input t u lt srcT countT refsT args dest u63 heapU)
    obtain ⟨floor,fit,outFit⟩:=start.limits
    have rootV : v.mem (frame+105)=root := (ready.baseKept u v heapV).trans ((heapU _ (by omega)).trans start.bases.1)
    obtain ⟨d,finish,layoutD,restored,di,doo,heapD⟩:=restoreBase (R:=cap σ) v floor fit (by omega) layoutV rootV
    exact ⟨(3*refs.length+26)+(1+(b+1)),d,by omega,.seq copy (.seq pick (.seq leaf finish)),
      layoutD,ready.final v d out ⟨layoutV,rows,posts,by simpa [sortedOrder] using position⟩ abstract restored heapD,
      di.trans (vi.trans (ui.trans ti)),doo.trans (vo.trans (uo.trans to_))⟩
  · exact ⟨native_select_errata_terminal_destination.2.2.1,native_install_errata_leaf_task.2,
      native_select_errata_terminal_destination.2.2.2⟩
  · intro cmp room
    exact ⟨native_copy_errata_sorted_leaf_input.2,native_select_errata_terminal_destination.2.2.1,
      native_install_errata_sorted_leaf_task.2 cmp room,native_select_errata_terminal_destination.2.2.2⟩
