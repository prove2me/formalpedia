-- Prove2me | solution 1 for DynApproxIdx.Main.native_queue_errata_payload
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:44:35.356101+00:00
-- url     : https://prove2.me/submissions/1f2c0a93-75ad-4ed7-9bfd-e9c9f13f79f5

import Definitions.hex_a4.hex_5b.Def_DynApproxIdx_Main_NativeErrataQueuePayload
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_ad.hex_8f.Thm_DynApproxIdx_Main_native_push_pop_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataQueuePayload DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataTaskStackIO (Job fields slot layout)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident descriptor)
open DynApproxIdx.Main.NativeErrataPushChildren (QueueAt)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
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
  · exact preserve

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem retainFields {R input n : ℕ} (u : NatState) (p51 : u.mem 8=input) (p52 : u.mem 9=n)
    (ptr : input < R) (size : n < R) :
    ∃ d,BEval R retain u 2 d ∧ d.mem 51=input ∧ d.mem 52=n ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠51 → j≠52 → d.mem j=u.mem j := by
  let a:=u.put 51 input
  let d:=a.put 52 n
  have p52A : a.mem 9=n := by simpa [a,NatState.put] using p52
  have first : BEval R (.set 51 (reg 8)) u 1 a :=
    putValue (regVal u 8 _ (by decide) p51 ptr)
  have next : BEval R (.set 52 (reg 9)) a 1 d :=
    putValue (regVal a 9 _ (by decide) p52A size)
  refine ⟨d,.seq first (.seq next (.skip _)),by simp [d,a,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v
  simp [d,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v]

private theorem small (r : ℕ) (h : r∈registers) : r < 63 := by simp [registers] at h;omega

private theorem tableEq (x : Resident) : (descriptor x).table=x.table := by rcases x with ⟨task,table⟩; cases task <;> rfl

private theorem commit {R frame count : ℕ} (u : NatState) (low : 128 ≤ frame) (high : frame+52 < R)
    (pr : u.mem 63=frame) (sz : u.mem 61=count) (fit : count < R) :
    ∃ d,BEval R writeCount u 1 d ∧ d.mem (frame+51)=count ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠frame+51 → d.mem j=u.mem j := by
  let d:=u.put (frame+51) count
  have addr : (NativeErrataCallFrame.address 51).eval u.mem=frame+51 := by change u.mem 63+51=_;rw [pr]
  have ar : (NativeErrataCallFrame.address 51).small R u.mem :=
    ⟨(regVal u 63 _ (by decide) pr (by omega)).2,by change 51 < R;omega⟩
  have safe : 128 ≤ (NativeErrataCallFrame.address 51).eval u.mem := by rw [addr];omega
  have direct : BEval R writeCount u 1 (u.put ((NativeErrataCallFrame.address 51).eval u.mem) ((reg 61).eval u.mem)) :=
    .store ar (Or.inr safe) (regVal u 61 _ (by decide) sz fit).2
  have run : BEval R writeCount u 1 d := by
    have x : (reg 61).eval u.mem=count := sz
    simpa only [addr,x] using direct
  exact ⟨d,run,by simp [d,NatState.put],rfl,rfl,fun _ ne=>by simp [d,NatState.put,Function.update_of_ne ne]⟩

theorem solution : NativeErrataQueuePayload.Spec := by
  constructor
  · intro R frame queue old x s ready
    let n:=(descriptor x).count
    obtain ⟨frameLo,frameHi⟩:=ready.frameFit
    obtain ⟨qLo,qFit⟩:=ready.queueFit
    obtain ⟨base,ptr,size⟩:=ready.pointers
    have room : queue+6*(old.length+1) < R := qFit
    have config := ready.config
    have countS : s.mem (frame+51)=old.length := config 5 (by change 5 < 6;decide)
    have f (v : ℕ) (mem : v∈(descriptor x).words) : v < R := ready.values v mem
    have countFit : n < R := f _ (by simp [n,Job.words])
    have tableFit : x.table < R := by rw [←tableEq x];exact f _ (by simp [Job.words])
    have guard : (0 : Expr).small R s.mem ∧ (reg 9).small R s.mem :=
      ⟨by change 0 < R;omega,(regVal s 9 _ (by decide) size countFit).2⟩
    by_cases empty : n=0
    · have off : (reg 9).eval s.mem ≤ (0 : Expr).eval s.mem := by change s.mem 9 ≤ 0;omega
      have eq : result old x=old := by simp [result,←show n=(descriptor x).count by rfl,empty]
      exact ⟨1,s,by decide,.no guard off (.skip s),base,eq.symm ▸ ready.oldReady,eq.symm ▸ countS,rfl,rfl,fun _ _ _ _=>rfl⟩
    have live : (0 : Expr).eval s.mem < (reg 9).eval s.mem := by change 0 < s.mem 9;omega
    obtain ⟨u,first,u51,u52,ui,uo,heapU⟩:=retainFields (R:=R) s ptr size tableFit countFit
    have atHeader : wordsAt u.mem (frame+46) (parameters (descriptor x) queue old.length) :=
      fun j jb=>(heapU _ (by omega) (by omega)).trans (config j jb)
    have u63 := (heapU 63 (by decide) (by decide)).trans base
    have headerFit (v : ℕ) (mem : v∈parameters (descriptor x) queue old.length) : v < R := by
      simp [parameters] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact f _ (by simp [Job.words])
      · exact f _ (by simp [Job.words])
      · exact f _ (by simp [Job.words])
      · exact f _ (by simp [Job.words])
      · omega
      · omega
    obtain ⟨v,read,got,v63,vi,vo,heapV⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=46) (rs:=registers) (xs:=parameters (descriptor x) queue old.length)
      frameLo (by exact frameHi) u63 rfl (by decide) small headerFit atHeader
    have regs : v.mem 47=(descriptor x).kind ∧ v.mem 48=(descriptor x).budget ∧ v.mem 49=(descriptor x).lowerReach ∧
      v.mem 50=(descriptor x).reach ∧ v.mem 59=queue ∧ v.mem 61=old.length := by simpa [registers,parameters] using got
    have current : fields.map v.mem=(descriptor x).words := by
      have v51 := (heapV 51 (by decide)).trans u51
      have v52 := (heapV 52 (by decide)).trans u52
      simp [fields,Job.words,regs.1,regs.2.1,regs.2.2.1,regs.2.2.2.1,v51,v52,tableEq]
    have layoutV : layout queue old.length frame v := ⟨regs.2.2.2.2.1,regs.2.2.2.2.2,v63⟩
    obtain ⟨w,emit,wLayout,ref,wi,wo,heapW⟩:=native_push_pop_errata_catalog_tasks.2.1 R queue old.length frame
      (descriptor x) v layoutV qLo qFit (by omega) current f
    obtain ⟨d,finish,updated,di,doo,heapD⟩:=commit w frameLo frameHi wLayout.2.2 wLayout.2.1 (by omega)
    have body : BEval R add s (2+(6+(10+1))) d := .seq first (.seq read (.seq emit finish))
    have eq : result old x=old++[x] := by simp [result,←show n=(descriptor x).count by rfl,empty]
    have noHeader (j : ℕ) (lo : queue ≤ j) (hi : j < slot queue (old.length+1)) : j≠frame+51 := by
      have := ready.separate
      omega
    have heapBefore (j : ℕ) (lo : 128 ≤ j) : v.mem j=s.mem j :=
      (heapV j (fun hj=>by have := small j hj;omega)).trans (heapU j (by omega) (by omega))
    refine ⟨20,d,le_rfl,.yes guard live body,(heapD 63 (by omega)).trans wLayout.2.2,?_,by simpa [eq] using updated,
      di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · rw [eq]
      intro i y loaded
      by_cases earlier : i < old.length
      · have remains : old[i]?=some y := by simpa [List.getElem?_append_left earlier] using loaded
        intro j jb
        have less : j < 6 := jb
        have lo : queue ≤ slot queue i+j := by unfold slot;omega
        have hi : slot queue i+j < slot queue old.length := by unfold slot;omega
        have cap : slot queue old.length ≤ slot queue (old.length+1) := by unfold slot;omega
        exact (heapD _ (noHeader _ lo (hi.trans_le cap))).trans
          ((heapW _ (by omega) (by omega) (Or.inl hi)).trans ((heapBefore _ (by omega)).trans (ready.oldReady i y remains j jb)))
      · have index : i=old.length := by
          have lt := (List.getElem?_eq_some_iff.mp loaded).choose
          simp only [List.length_append,List.length_cons,List.length_nil] at lt
          omega
        subst i
        rw [List.getElem?_append_right (le_refl _),Nat.sub_self] at loaded
        have hit : x=y := Option.some.inj loaded
        subst y
        intro j jb
        have less : j < 6 := jb
        have lo : queue ≤ slot queue old.length+j := by unfold slot;omega
        have hi : slot queue old.length+j < slot queue (old.length+1) := by unfold slot;omega
        exact (heapD _ (noHeader _ lo hi)).trans (ref j jb)
    · intro j low ne outside
      exact (heapD j ne).trans ((heapW j (by omega) (by omega) outside).trans (heapBefore j low))
  · have first : retain.room := by dsimp [retain,cmds,Cmd.room,Expr.need];decide
    have last : writeCount.room := by dsimp [writeCount,NativeErrataCallFrame.address,Cmd.room,Expr.need];decide
    exact ⟨by decide,⟨first,(native_save_and_restore_errata_call_frame.2.2 46 registers small).2,
      native_push_pop_errata_catalog_tasks.2.2.2,last⟩,trivial⟩
