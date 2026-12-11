-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_recursive_errata_catalog_execution
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:55:31.528407+00:00
-- url     : https://prove2.me/submissions/cf2cbf10-3a56-45b6-b0fc-760fb49d8a51

import Definitions.hex_77.hex_cf.Def_DynApproxIdx_Main_NativeErrataBoundedCatalogStack
import Theorems.hex_cd.hex_41.Thm_DynApproxIdx_Main_native_charge_errata_task_trace
import Theorems.hex_5b.hex_8a.Thm_DynApproxIdx_Main_native_read_write_resident_errata_task_stack
import Theorems.hex_01.hex_b7.Thm_DynApproxIdx_Main_native_dispatch_errata_catalog_tasks
import Theorems.hex_ea.hex_2b.Thm_DynApproxIdx_Main_native_prune_empty_errata_catalog_tasks
import Theorems.hex_1f.hex_c9.Thm_DynApproxIdx_Main_native_bound_errata_catalog_stack_work
import Theorems.hex_ad.hex_8f.Thm_DynApproxIdx_Main_native_push_pop_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataBoundedCatalogStack DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataRunCatalogStack (program logical pending Trace)
open DynApproxIdx.Main.NativeErrataTraceCharge (weight rows)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataCatalogStack (potential credit)
open DynApproxIdx.Main.NativeErrataPruneCatalogTasks (active prune catalogs)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident descriptor)
open DynApproxIdx.Main.NativeErrataTaskStackIO (layout slot pop)
open DynApproxIdx.Main.ErrataBuckets (Entry)
set_option maxHeartbeats 1500000

private theorem finishedLayout {R base frame : ℕ} (u : NatState) (regs : layout base 0 frame u) (big : 0 < R) :
    ∀ edit sorted leaf family,BEval R (program edit sorted leaf family) u 1 u := by
  intro edit sorted leaf family
  have atZero : u.mem 61=0 := regs.2.1
  have ok : (0 : Expr).small R u.mem ∧ (reg 61).small R u.mem := ⟨big,Or.inl (by decide),atZero.symm ▸ big⟩
  exact .stop ok (by change u.mem 61 ≤ 0;rw [atZero])

theorem solution : NativeErrataBoundedCatalogStack.Spec := by
  intro edit R base frame sorted leaf family I done stack s C ready
  let rate : Resident×ℕ→ℕ := fun x=>13+x.2
  have low := ready.baseLow
  have fit := ready.frameFit
  have go (fuel : ℕ) (xs : List Resident) (built : List (List Entry)) (u : NatState)
      (budget : potential edit (logical xs) ≤ fuel) (live : ∀ x∈xs,active x.task=true) (inv : I built xs u) :
      ∃ (d : NatState) (trace : List (Resident×ℕ)),BEval R (program edit sorted leaf family) u ((trace.map rate).sum+1) d ∧
        Trace edit xs trace ∧ trace.length ≤ potential edit (logical xs) ∧ (∀x∈trace,x.2≤C*(1+weight edit x.1)) ∧
        I (built++pending edit xs) [] d ∧ layout base 0 frame d ∧ d.input=u.input ∧ d.output=u.output := by
    induction fuel generalizing xs built u with
    | zero =>
      cases xs with
      | nil =>
        obtain ⟨args,_,space,_⟩:=ready.memory built [] u inv
        have big : 0 < R := by have : base < R := space;omega
        exact ⟨u,[],finishedLayout u args big _ _ _ _,.done,by simp [potential,logical],by simp,by simpa [pending,logical] using inv,args,rfl,rfl⟩
      | cons x xs =>
        have drop := native_bound_errata_catalog_stack_work.1 edit x.task (live x (by simp))
        change credit edit x.task+potential edit (logical xs) ≤ 0 at budget
        omega
    | succ fuel ih =>
      cases xs with
      | nil =>
        obtain ⟨args,_,space,_⟩:=ready.memory built [] u inv
        have big : 0 < R := by have : base < R := space;omega
        exact ⟨u,[],finishedLayout u args big _ _ _ _,.done,by simp [potential,logical],by simp,by simpa [pending,logical] using inv,args,rfl,rfl⟩
      | cons x xs =>
        have liveX : active x.task=true := live x (by simp)
        obtain ⟨args,stored,space,bounds⟩:=ready.memory built (x::xs) u inv
        have topNow : u.mem 61=xs.length+1 := args.2.1
        have topFit : xs.length+1 < R := by change base+6*(xs.length+1) < R at space;omega
        have xFit := bounds x (by simp)
        obtain ⟨v,popped,regsV,values,storedV,vi,vo,heap⟩:=native_read_write_resident_errata_task_stack.1
          R base frame x xs u args low space fit stored xFit
        obtain ⟨a,w,children,ab,body,listed,next,wi,wo⟩:=ready.afterPop built x xs u v inv regsV storedV values vi vo heap
        have dispatch := native_dispatch_errata_catalog_tasks.2.1 edit sorted leaf family R x.table a x.task v w
          (by omega) values xFit body
        obtain ⟨expected,liveChildren⟩:=native_prune_empty_errata_catalog_tasks.1 edit x.task
        have alive (y : Resident) (member : y∈children++xs) : active y.task=true := by
          rcases List.mem_append.mp member with here | later
          · have h : y.task∈logical children := List.mem_map.mpr ⟨y,here,rfl⟩
            exact (liveChildren _ (listed ▸ h)).1
          · exact live y (List.mem_cons_of_mem _ later)
        have after := native_bound_errata_catalog_stack_work.1 edit x.task liveX
        have pEq : potential edit (logical (children++xs))=potential edit (prune edit x.task).2+potential edit (logical xs) := by
          change potential edit ((children++xs).map Resident.task)=_
          rw [List.map_append,show children.map Resident.task=(prune edit x.task).2 from listed]
          simp [potential,logical]
        have starting : potential edit (logical (x::xs))=credit edit x.task+potential edit (logical xs) := rfl
        have shorter : potential edit (logical (children++xs)) < potential edit (logical (x::xs)) := by omega
        obtain ⟨d,tr,rest,trace,visited,costs,complete,atEnd,di,doo⟩:=ih (children++xs) (built++(prune edit x.task).1) w
          (by omega) alive next
        have guard : (0 : Expr).small R u.mem ∧ (reg 61).small R u.mem :=
          ⟨by change 0 < R;omega,Or.inl (by decide),topNow.symm ▸ topFit⟩
        have test : (0 : Expr).eval u.mem < (reg 61).eval u.mem := by change 0 < u.mem 61;omega
        have run : BEval R (program edit sorted leaf family) u
            (1+(10+(2+a))+((tr.map rate).sum+1)) d := .more guard test (.seq popped dispatch) rest
        have pay : ((((x,a)::tr).map rate).sum+1)=1+(10+(2+a))+((tr.map rate).sum+1) := by
          change 13+a+(tr.map rate).sum+1=_
          omega
        have outputEq : (built++(prune edit x.task).1)++pending edit (children++xs)=built++pending edit (x::xs) := by
          dsimp [pending,logical]
          rw [List.map_append,show children.map Resident.task=(prune edit x.task).2 from listed,List.flatMap_append]
          rw [List.map_cons,List.flatMap_cons,expected]
          simp only [List.append_assoc]
        refine ⟨d,(x,a)::tr,pay.symm ▸ run,.step x xs children a tr listed trace,
          by rw [List.length_cons];omega,?_,outputEq ▸ complete,atEnd,di.trans (wi.trans vi),doo.trans (wo.trans vo)⟩
        intro y member
        rcases List.mem_cons.mp member with rfl | here
        · exact ab
        · exact costs y here
  obtain ⟨d,tr,run,trace,count,costs,done,regs,di,doo⟩:=
    go (potential edit (logical stack)) stack done s (le_refl _) ready.live ready.start
  exact ⟨(tr.map rate).sum+1,d,tr,(native_charge_errata_task_trace.2 edit stack tr C trace count costs).2,
    run,trace,count,done,regs,di,doo⟩
