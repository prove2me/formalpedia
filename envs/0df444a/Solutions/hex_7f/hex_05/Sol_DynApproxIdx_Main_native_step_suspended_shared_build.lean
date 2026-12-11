-- Prove2me | solution 1 for DynApproxIdx.Main.native_step_suspended_shared_build
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:50:28.576619+00:00
-- url     : https://prove2.me/submissions/7ca6614f-ba69-4546-8dd5-612429a0e793

import Definitions.hex_6d.hex_52.Def_DynApproxIdx_Main_NativeSharedBuildStep
import Theorems.hex_a6.hex_3f.Thm_DynApproxIdx_Main_native_access_suspended_build_word_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeSharedBuildStep
open DynApproxIdx.Main.NativeSavedWordFrame (slot fetch save setPC)

set_option maxHeartbeats 2000000

private theorem slotPos {f i : ℕ} (low : 128 ≤ f) : 128 ≤ slot f i := by unfold slot;omega
private theorem mappedPos {f i : ℕ} (low : 128 ≤ f) (valid : visible f i) : 128 ≤ mapped f i := by
  rcases valid with h|h
  · rw [mapped,if_pos h];exact slotPos low
  · rw [mapped,if_neg (by have := h.1;omega)]
    exact h.1
private theorem mappedApart {f i : ℕ} (valid : visible f i) : mapped f i≠f := by
  rcases valid with h|h
  · simp [mapped,h,slot];omega
  · have ⟨floor,range⟩:=h
    rw [mapped,if_neg (by omega)]
    omega
private theorem mappedInject {f i j : ℕ} (hi : visible f i) (hj : visible f j) (eq : mapped f i=mapped f j) : i=j := by
  rcases hi with lo|⟨a,ha⟩ <;> rcases hj with lj|⟨b,hb⟩
  · simp [mapped,lo,lj,slot] at eq
    exact eq
  · rw [mapped,if_pos lo,mapped,if_neg (by omega)] at eq
    unfold slot at eq
    omega
  · rw [mapped,if_neg (by omega),mapped,if_pos lj] at eq
    unfold slot at eq
    omega
  · rwa [mapped,if_neg (by omega),mapped,if_neg (by omega)] at eq

private theorem localFetch {w f r dst : ℕ} (s : State w) (floor : 128 ≤ f) (fit : f+129 < 2^w)
    (pointer : (s.mem 63).toNat=f) (loc : r < 128) (dstLo : dst < 6) :
    ∃ (cost : ℕ) (u : State w),cost ≤ (fetch r dst).size ∧ Exec (fetch r dst) s cost u ∧
      u.mem dst=image f s r ∧ (u.mem 63).toNat=f ∧ u.input=s.input ∧ u.output=s.output ∧
      ∀i,(8 ≤ i ∨ i < 6) → i≠dst → u.mem i=s.mem i := by
  obtain ⟨t,u,bnd,code,val,ui,uo,heap⟩:=native_access_suspended_build_word_frame.1 w f r dst s
    ⟨floor,by unfold slot;omega,pointer⟩ dstLo
  have frm := (congrArg BitVec.toNat (heap 63 (by simp;omega))).trans pointer
  exact ⟨t,u,bnd,code,by simpa [image,mapped,loc] using val,frm,ui.symm,uo.symm,
    fun i hi ne=>heap i (by simp [ne];omega)⟩

private theorem localSave {w f r src : ℕ} (s : State w) (floor : 128 ≤ f) (fit : f+129 < 2^w)
    (pointer : (s.mem 63).toNat=f) (loc : r < 128) (srcLo : src < 6) :
    ∃ (cost : ℕ) (u : State w),cost ≤ (save r src).size ∧ Exec (save r src) s cost u ∧
      (u.mem 63).toNat=f ∧ u.input=s.input ∧ u.output=s.output ∧
      ∀i,8 ≤ i → u.mem i=Function.update s.mem (slot f r) (s.mem src) i := by
  obtain ⟨t,u,bnd,code,value,ui,uo,heap⟩:=native_access_suspended_build_word_frame.2.1 w f r src s
    ⟨floor,by unfold slot;omega,pointer⟩ srcLo
  have frm := (congrArg BitVec.toNat (heap 63 (by simp [slot];omega))).trans pointer
  refine ⟨t,u,bnd,code,frm,ui.symm,uo.symm,?_⟩
  intro i low
  by_cases same : i=slot f r
  · subst i
    simpa using value
  · rw [Function.update_of_ne same]
    exact heap _ (by simp [same];omega)

private def Effect {w : ℕ} (f : ℕ) (changeCell : Option (ℕ×BitVec w)) (s u : State w) : Prop :=
  (u.mem 63).toNat=f ∧ u.input=s.input ∧ u.output=s.output ∧
  ∀i,8 ≤ i → u.mem i=update s.mem (changeCell.map (fun x=>(mapped f x.1,x.2))) i

private theorem represent {w f : ℕ} {effect : Option (ℕ×BitVec w)} {s u d : State w}
    (floor : 128 ≤ f) (ends : Effect f effect s u)
    (effectSafe : ∀x∈effect.toList,visible f x.1)
    (spill : NativeSavedWordFrame.Frame u d [2,3,f]) :
    (d.mem 63).toNat=f ∧ (∀i,visible f i → image f d i=update (image f s) effect i) ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀i,8 ≤ i → i≠f → i∉written f effect → d.mem i=s.mem i := by
  obtain ⟨fp,ui,uo,past⟩:=ends
  obtain ⟨di,doo,heap⟩:=spill
  have kept (i : ℕ) (above : 8 ≤ i) (ne : i≠f) : d.mem i=u.mem i := heap _ (by simp [ne];omega)
  refine ⟨(congrArg BitVec.toNat (heap 63 (by simp;omega))).trans fp,?_,di.symm.trans ui,doo.symm.trans uo,?_⟩
  · intro i valid
    have low := mappedPos floor valid
    unfold image
    rw [kept _ (by omega) (mappedApart valid),past _ (by omega)]
    cases effect with
    | none => rfl
    | some x =>
      obtain ⟨j,v⟩:=x
      have jSafe : visible f j := effectSafe (j,v) (by simp)
      change Function.update s.mem (mapped f j) v (mapped f i)=Function.update (image f s) j v i
      by_cases eq : i=j
      · subst i
        simp
      · rw [Function.update_of_ne eq,Function.update_of_ne (fun h=>eq (mappedInject valid jSafe h))]
        rfl
  · intro i above ne off
    rw [kept _ above ne,past _ above]
    cases effect with
    | none => rfl
    | some x =>
      have different : i≠mapped f x.1 := by simpa [written] using off
      exact Function.update_of_ne different _ _

private theorem straightBody {w f pc : ℕ} (o : NativeSharedBuildStep.Op) (s : State w)
    (ready : Ready f pc o s) :
    ∃ (cost : ℕ) (u : State w),cost ≤ o.body.size ∧ Exec o.body s cost u ∧ Effect f (o.writes f s) s u := by
  obtain ⟨floor,fit,pointer⟩:=ready.frame
  have rf := ready.regs
  have localRead r dst (rFit : r<128) (dstFit : dst<6) :=
    localFetch s floor fit pointer rFit dstFit
  cases o with
  | one d =>
    have hd := rf d (by simp [NativeSharedBuildStep.Op.regs])
    let u:=put s 2 1
    have us : u.mem 63=s.mem 63 := by simp [u,put,Function.update_of_ne (by decide : (63:ℕ)≠2)]
    obtain ⟨q,d',ticks,ran,fd,di,doo,heap⟩:=localSave u floor fit ((congrArg BitVec.toNat us).trans pointer) hd (by decide : 2<6)
    refine ⟨1+q,d',by simp [NativeSharedBuildStep.Op.body,Block.size];omega,.seq (.prim rfl) ran,fd,di,doo,?_⟩
    intro i hi
    rw [heap _ hi]
    change Function.update u.mem (slot f d) (u.mem 2) i=Function.update s.mem (mapped f d) 1 i
    rw [mapped,if_pos hd]
    by_cases h : i=slot f d
    · subst i;simp [u,put]
    · simp [u,put,Function.update_of_ne h,Function.update_of_ne (show i≠2 by omega)]
  | copy d r =>
    have hd := rf d (by simp [NativeSharedBuildStep.Op.regs])
    have hr := rf r (by simp [NativeSharedBuildStep.Op.regs])
    obtain ⟨q,u,b₁,c₁,read,uf,ui,uo,heapU⟩:=localRead r 0 hr (by decide)
    obtain ⟨v,d',b₂,c₂,df,di,doo,heapD⟩:=localSave u floor fit uf hd (by decide : 0<6)
    refine ⟨q+v,d',by simp [NativeSharedBuildStep.Op.body,Block.size];omega,.seq c₁ c₂,df,di.trans ui,doo.trans uo,?_⟩
    intro i hi
    rw [heapD _ hi,read]
    change Function.update u.mem (slot f d) (image f s r) i=Function.update s.mem (mapped f d) (image f s r) i
    rw [mapped,if_pos hd]
    by_cases h : i=slot f d
    · subst i;simp
    · simp [Function.update_of_ne h,heapU _ (.inl hi) (by omega)]
  | arithmetic kind d x y =>
    have hd := rf d (by simp [NativeSharedBuildStep.Op.regs])
    have hx := rf x (by simp [NativeSharedBuildStep.Op.regs])
    have hy := rf y (by simp [NativeSharedBuildStep.Op.regs])
    obtain ⟨q,u,b₁,c₁,r₁,uf,ui,uo,heapU⟩:=localRead x 0 hx (by decide)
    obtain ⟨v,z,b₂,c₂,r₂,zf,zi,zo,heapZ⟩:=localFetch u floor fit uf hy (by decide : 1<6)
    have both : z.mem 0=image f s x := (heapZ 0 (.inr (by decide)) (by decide)).trans r₁
    have other : z.mem 1=image f s y := r₂.trans (heapU _ (.inl (by have := mappedPos floor (.inl hy);omega)) (by have := mappedPos floor (.inl hy);omega))
    let a:=put z 2 (kind.word (image f s x) (image f s y))
    have eval : Exec (.prim (kind.prim 2 0 1)) z 1 a := by
      apply Exec.prim
      unfold a
      rw [←both,←other]
      cases kind <;> rfl
    have af : (a.mem 63).toNat=f := by simpa [a,put] using zf
    obtain ⟨n,d',b₃,c₃,df,di,doo,heapD⟩:=localSave a floor fit af hd (by decide : 2<6)
    refine ⟨q+(v+(1+n)),d',by simp [NativeSharedBuildStep.Op.body,Block.size];omega,
      .seq c₁ (.seq c₂ (.seq eval c₃)),df,di.trans (zi.trans ui),doo.trans (zo.trans uo),?_⟩
    intro i hi
    rw [heapD _ hi]
    change Function.update a.mem (slot f d) (a.mem 2) i=Function.update s.mem (mapped f d) (kind.word (image f s x) (image f s y)) i
    rw [mapped,if_pos hd]
    by_cases h : i=slot f d
    · subst i;simp [a,put]
    · simp only [Function.update_of_ne h]
      exact (by simp [a,put,Function.update_of_ne (show i≠2 by omega)] : a.mem i=z.mem i).trans
        ((heapZ _ (.inl hi) (by omega)).trans (heapU _ (.inl hi) (by omega)))
  | load d p =>
    have hd := rf d (by simp [NativeSharedBuildStep.Op.regs])
    have hp := rf p (by simp [NativeSharedBuildStep.Op.regs])
    have perm := ready.heaps p rfl
    obtain ⟨q,u,b₁,c₁,ptr,uf,ui,uo,heapU⟩:=localRead p 0 hp (by decide)
    let address:=(image f s p).toNat
    have bound : 128 ≤ address := perm.1
    have val : u.mem (u.mem 0).toNat=image f s address := by
      rw [ptr]
      change u.mem address=image f s address
      rw [image,mapped,if_neg (by omega)]
      exact heapU _ (.inl (by omega)) (by omega)
    let a:=put u 2 (image f s address)
    have eval : Exec (.prim (.load 2 0)) u 1 a := .prim (by simp [a,Prim.eval,val])
    have af : (a.mem 63).toNat=f := by simpa [a,put] using uf
    obtain ⟨n,d',b₂,c₂,df,di,doo,heapD⟩:=localSave a floor fit af hd (by decide : 2<6)
    refine ⟨q+(1+n),d',by simp [NativeSharedBuildStep.Op.body,Block.size];omega,
      .seq c₁ (.seq eval c₂),df,di.trans ui,doo.trans uo,?_⟩
    intro i hi
    rw [heapD _ hi]
    change Function.update a.mem (slot f d) (a.mem 2) i=Function.update s.mem (mapped f d) (image f s address) i
    rw [mapped,if_pos hd]
    by_cases h : i=slot f d
    · subst i;simp [a,put]
    · simp only [Function.update_of_ne h]
      exact (by simp [a,put,Function.update_of_ne (show i≠2 by omega)] : a.mem i=u.mem i).trans
        (heapU _ (.inl hi) (by omega))
  | store p r =>
    have hp := rf p (by simp [NativeSharedBuildStep.Op.regs])
    have hr := rf r (by simp [NativeSharedBuildStep.Op.regs])
    have perm := ready.heaps p rfl
    obtain ⟨q,u,b₁,c₁,ptr,uf,ui,uo,heapU⟩:=localRead p 0 hp (by decide)
    obtain ⟨v,z,b₂,c₂,src,zf,zi,zo,heapZ⟩:=localFetch u floor fit uf hr (by decide : 1<6)
    have actualPtr : (z.mem 0).toNat=(image f s p).toNat := by rw [heapZ _ (.inr (by decide : 0<6)) (by decide),ptr]
    have actualVal : z.mem 1=image f s r := src.trans
      (heapU _ (.inl (by have := mappedPos floor (.inl hr);omega)) (by have := mappedPos floor (.inl hr);omega))
    let address:=(image f s p).toNat
    have lo : 128 ≤ address := perm.1
    let a:=put z address (image f s r)
    have eval : Exec (.prim (.store 0 1)) z 1 a := .prim (by simp [a,Prim.eval,actualPtr,actualVal,address])
    have af : (a.mem 63).toNat=f := by simpa [a,put,Function.update_of_ne (show 63≠address by omega)] using zf
    refine ⟨q+(v+1),a,by simp [NativeSharedBuildStep.Op.body,Block.size];omega,.seq c₁ (.seq c₂ eval),
      af,zi.trans ui,zo.trans uo,?_⟩
    intro i hi
    change Function.update z.mem address (image f s r) i=Function.update s.mem (mapped f address) (image f s r) i
    rw [mapped,if_neg (by omega)]
    by_cases here : i=address
    · subst i;simp
    · rw [Function.update_of_ne here,Function.update_of_ne here]
      exact (heapZ _ (.inl hi) (by omega)).trans (heapU _ (.inl hi) (by omega))
  | branch r j => exact ⟨0,s,le_rfl,.skip _,pointer,rfl,rfl,fun _ _=>rfl⟩
  | jump j => exact ⟨0,s,le_rfl,.skip _,pointer,rfl,rfl,fun _ _=>rfl⟩

private theorem writesSafe {w f pc : ℕ} {o : NativeSharedBuildStep.Op} {s : State w} (r : Ready f pc o s) :
    ∀x∈(o.writes f s).toList,visible f x.1 := by
  intro x hx
  have cover := r.regs
  cases o <;> simp [NativeSharedBuildStep.Op.writes] at hx
  all_goals subst x
  case store p z => exact .inr (r.heaps p rfl)
  all_goals exact .inl (cover _ (by simp [NativeSharedBuildStep.Op.regs]))

private theorem finishStraight {w f pc : ℕ} (o : NativeSharedBuildStep.Op) (s : State w)
    (ready : Ready f pc o s)
    (code : o.block pc=Block.seq o.body (setPC (pc+1))) (jump : o.destination f s pc=pc+1) :
    ∃ (cost : ℕ) (d : State w),cost ≤ (o.block pc).size ∧ Exec (o.block pc) s cost d ∧ Result f pc o s d := by
  obtain ⟨q,u,h,b,work⟩:=straightBody o s ready
  obtain ⟨t,d,tb,endAt,loc,frame⟩:=native_access_suspended_build_word_frame.2.2 w f (pc+1) u
    ready.frame.1 work.1 ready.jumpFits.1
  have summary := represent ready.frame.1 work (writesSafe ready) frame
  exact ⟨q+t,d,by simpa [code,Block.size] using Nat.add_le_add h tb,code ▸ .seq b endAt,loc.trans jump.symm,summary⟩

theorem solution : NativeSharedBuildStep.Spec := by
  intro w f pc o s ready
  cases o with
  | one d => exact finishStraight _ s ready rfl rfl
  | copy d r => exact finishStraight _ s ready rfl rfl
  | arithmetic kind d x y => exact finishStraight _ s ready rfl rfl
  | load d p => exact finishStraight _ s ready rfl rfl
  | store p r => exact finishStraight _ s ready rfl rfl
  | jump j =>
    have h := ready.jumpFits.2 j (by simp [NativeSharedBuildStep.Op.jumps])
    obtain ⟨t,d,tb,run,loc,frame⟩:=native_access_suspended_build_word_frame.2.2 w f j s ready.frame.1 ready.frame.2.2 h
    have same : Effect f ((NativeSharedBuildStep.Op.jump j).writes f s) s s :=
      ⟨ready.frame.2.2,rfl,rfl,fun _ _=>rfl⟩
    exact ⟨t,d,tb,run,loc,represent ready.frame.1 same (writesSafe ready) frame⟩
  | branch r j =>
    have h := ready.jumpFits.2 j (by simp [NativeSharedBuildStep.Op.jumps])
    have rr := ready.regs r (by simp [NativeSharedBuildStep.Op.regs])
    obtain ⟨q,u,qb,initial,bit,uf,ui,uo,heap⟩:=localFetch s ready.frame.1 ready.frame.2.1 ready.frame.2.2 rr (by decide : 0<6)
    have same : Effect f ((NativeSharedBuildStep.Op.branch r j).writes f s) s u :=
      ⟨uf,ui,uo,fun i hi=>heap _ (.inl hi) (by omega)⟩
    cases b : (image f s r).msb
    · obtain ⟨t,d,tb,run,loc,frame⟩:=native_access_suspended_build_word_frame.2.2 w f (pc+1) u ready.frame.1 uf ready.jumpFits.1
      refine ⟨q+(1+t+1),d,?_,.seq initial (.no (bit ▸ b) run),?_,represent ready.frame.1 same (writesSafe ready) frame⟩
      · simp [NativeSharedBuildStep.Op.block,Block.size];omega
      · simpa [NativeSharedBuildStep.Op.destination,b] using loc
    · obtain ⟨t,d,tb,run,loc,frame⟩:=native_access_suspended_build_word_frame.2.2 w f j u ready.frame.1 uf h
      refine ⟨q+(1+t),d,?_,.seq initial (.yes (bit ▸ b) run),?_,represent ready.frame.1 same (writesSafe ready) frame⟩
      · simp [NativeSharedBuildStep.Op.block,Block.size];omega
      · simpa [NativeSharedBuildStep.Op.destination,b] using loc
