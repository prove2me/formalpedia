-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_service_batch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:37:32.503466+00:00
-- url     : https://prove2.me/submissions/38b5a274-48be-493d-b955-e99f5a8261a3

import Definitions.hex_c1.hex_6e.Def_DynApproxIdx_Main_NativeServiceBatch
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.ServiceImage DynApproxIdx.Main.NativeFIFO.ServiceBatch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
private theorem wordAt {w} {T : List ℕ} (a : ℕ) (u : Config w) (span : ℕ) (j : ℕ) (hj : j<T.length) (arr : ScanSlot u a span (T.map TextScan.emit)) :
    u.mem (a+(2*j+2))=BitVec.ofNat w (T[j]?.getD 0) := by
  have atWord (xs : List ℕ) (i : ℕ) (h : i<xs.length) :
      (TextScan.words (xs.map TextScan.emit))[2*i+1]?=xs[i]? := by
    induction xs generalizing i with
    | nil=>simp at h
    | cons x xs ih=>cases i with
      | zero=>rfl
      | succ i=>simp only [List.length_cons,Nat.succ_lt_succ_iff] at h
                simpa [TextScan.words,show 2*(i+1)+1=(2*i+1)+1+1 by omega] using ih i h
  have len (xs : List ℕ) : (TextScan.words (xs.map TextScan.emit)).length=2*xs.length := by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>change (TextScan.words (xs.map TextScan.emit)).length+2=_;rw [ih];simp;omega
  have t:=arr.data (2*j+1) (by rw [len];omega)
  rw [atWord T j hj] at t;convert t using 2 <;> omega
private theorem slotFromArray {w} (k : ℕ) (T : List ℕ) (d : BankConfig w) (source : Config w) (a span : ℕ)
    (view : ∀j,d.cells (snapshotBank,j)=source.mem j) (ptr : d.cpu.mem Reg.nextText=BitVec.ofNat w a)
    (arr : ScanSlot source a span (T.map TextScan.emit)) (fit : a+2*T.length+2<2^w) (i : ℕ) :
    snapshotSlot (LaunchImage.view d) i (max T.length (2^k)) T.length=slot w (snapshotJob k T i) := by
  have data (j : ℕ) (h:j<T.length) :
      d.cells (snapshotBank,(d.cpu.mem Reg.nextText+BitVec.ofNat w (2*j+2)).toNat)=BitVec.ofNat w (T[j]?.getD 0) := by
    rw [ptr,BitVec.ofNat_add_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),view];exact wordAt a source span j h arr
  by_cases ins:i < max T.length (2^k) <;> simp [snapshotSlot,snapshotJob,slot,ins,LaunchImage.view]
  by_cases letter:i<T.length
  · simpa [letter] using data i letter
  · simp [letter,List.getElem?_eq_none (by omega : T.length ≤ i)]
private theorem snapshotHead {w} {k T bg c i h q pending} (wf : @Ready w k T bg c i h q pending) (hq : 0<q) :
    snapshotSlot (LaunchImage.view c) i (max T.length (2^k)) T.length=slot w (snapshotJob k T i) := by
  by_cases ins:i < max T.length (2^k) <;> simp [snapshotSlot,snapshotJob,slot,ins,LaunchImage.view]
  by_cases letter:i<T.length
  · simpa [letter] using wf.text hq i letter
  · simp [letter,List.getElem?_eq_none (by omega : T.length ≤ i)]
private theorem stagedInput {w} {d : BankConfig w} {o : Op} {q : ℕ} (sel : keepsOp false o=true) (st : Staged d (slot w o) q)
    (empty : d.cpu.input=[]) (fit : 0<w) (v : Config w) : JobInput d (feed v o.words) o.words := by
  have nz:w≠0 := by omega
  cases o with
  | qry=>simp [keepsOp] at sel
  | ins j x=>
    obtain ⟨ta,po,le,hl,raw,_⟩:=st
    have lx : d.cpu.mem Reg.letter=BitVec.ofNat w x := le rfl
    refine ⟨by simp [Op.words],?_,?_,?_,by simp [feed,empty]⟩
    · simpa [Reg.headerLeft,Op.words,slot] using hl
    · simpa [Reg.rawLeft,empty] using raw
    · intro a ha;change a<3 at ha;interval_cases a <;> first | exact ta | exact po | exact lx
  | del j=>
    obtain ⟨ta,po,_,hl,raw,_⟩:=st
    refine ⟨by simp [Op.words],?_,?_,?_,by simp [feed,empty]⟩
    · simpa [Reg.headerLeft,Op.words,slot,nz] using hl
    · simpa [Reg.rawLeft,empty] using raw
    · intro a ha;change a<2 at ha;interval_cases a <;> first | exact ta | exact po
private theorem queueErase {w} (c : (ℕ×ℕ)→₀BitVec w) (h a : ℕ) :
    queueRead (queueWrite c queueBank h default) queueBank a=if a=h then default else queueRead c queueBank a := by
  by_cases ha:a=h
  · subst a;simp [queueWrite,queueRead,queueBank,Finsupp.update_apply]
  · simp [queueWrite,queueRead,queueBank,Finsupp.update_apply,ha]
private theorem blankOther {w} (c : (ℕ×ℕ)→₀BitVec w) (h a : ℕ) :
    queueWrite c queueBank h default (snapshotBank,a)=c (snapshotBank,a) := by simp [queueWrite,queueBank,snapshotBank,Finsupp.update_apply]
private theorem nextQueue {w} {k T bg c i h q o os} (wf : @Ready w k T bg c i h q (o::os)) (a : ℕ) :
    queueRead (queueWrite c.cells queueBank h default) queueBank a=if h+1≤a then ((os.map (slot w))[a-(h+1)]?).getD default else default := by
  rw [queueErase,wf.queue]
  by_cases lo:a<h
  · simp [show a≠h by omega,show ¬h≤a by omega,show ¬h+1≤a by omega]
  by_cases eq:a=h
  · subst a;simp
  · have hh:h+1≤a := by omega
    simp only [if_neg eq,if_pos (show h≤a by omega),if_pos hh,List.map_cons]
    rw [show a-h=(a-(h+1))+1 by omega,List.getElem?_cons_succ]
private theorem moreJobs (k : ℕ) (T : List ℕ) (i : ℕ) (pending : List Op) (lt : i<snapshotJobs k T) :
    waiting k T i pending=snapshotJob k T i::waiting k T (i+1) pending := by
  let n:=snapshotJobs k T-(i+1)
  have nh:snapshotJobs k T-i=n+1 := by dsimp [n];omega
  unfold waiting snapshotBatch;rw [nh,List.range_succ_eq_map];simp [List.map_map,Function.comp_def,n,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
private abbrev unchanged (r : ℕ) := r∉([16,17,18,20,21,24,25,64,68,69,70,98,109]:List ℕ)
private theorem evolve {w k T bg} {u d : BankConfig w} {i h q pending} (wf : @Ready w k T bg u i h q pending)
    {i' h' q' pending'} (fr : ∀r,unchanged r → d.cpu.mem r=u.cpu.mem r)
    (svc : d.cpu.mem Reg.service=BitVec.ofNat w q') (cur : d.cpu.mem Reg.snapCursor=BitVec.ofNat w i')
    (head : d.cpu.mem Reg.head=BitVec.ofNat w h') (same : h'+pending'.length=h+pending.length) (le : q'≤q)
    (slots : ∀ a,queueRead d.cells queueBank a=if h'≤a then ((pending'.map (slot w))[a-h']?).getD default else default)
    (edits : ∀ o∈pending',keepsOp false o=true) (snap : ∀a,d.cells (snapshotBank,a)=u.cells (snapshotBank,a)) : Ready k T bg d i' h' q' pending' := by
  refine ⟨(fr _ (by decide)).trans wf.one,(fr _ (by decide)).trans wf.zero,(fr _ (by decide)).trans wf.two,(fr _ (by decide)).trans wf.three,
    (fr _ (by decide)).trans wf.queueOne,(fr _ (by decide)).trans wf.queueZero,(fr _ (by decide)).trans wf.bgBank,svc,cur,(fr _ (by decide)).trans wf.limit,
    (fr _ (by decide)).trans wf.scale,(fr _ (by decide)).trans wf.size,head,?_,slots,edits,?_⟩
  · rw [same,fr _ (by decide)];exact wf.tail
  · intro qq j hj;rw [fr _ (by decide),snap];exact wf.text (by omega) j hj
private theorem transport {w k T bg} {c d : BankConfig w} {i h q pending} (wf : @Ready w k T bg c i h q pending)
    (file : ∀r,22≤r → r<128 → d.cpu.mem r=c.cpu.mem r) (one : d.cpu.mem Reg.one=c.cpu.mem Reg.one)
    (zero : d.cpu.mem Reg.zero=c.cpu.mem Reg.zero) (banks : ∀ b : ℕ,3≤b → ∀a,d.cells (b,a)=c.cells (b,a)) : Ready k T bg d i h q pending := by
  have qr (a : ℕ) : queueRead d.cells queueBank a=queueRead c.cells queueBank a := by
    unfold queueRead;rw [banks _ (by decide),banks _ (by decide),banks _ (by decide)]
  refine ⟨one.trans wf.one,zero.trans wf.zero,(file _ (by decide) (by decide)).trans wf.two,(file _ (by decide) (by decide)).trans wf.three,
      (file _ (by decide) (by decide)).trans wf.queueOne,(file _ (by decide) (by decide)).trans wf.queueZero,(file _ (by decide) (by decide)).trans wf.bgBank,
      (file _ (by decide) (by decide)).trans wf.budget,(file _ (by decide) (by decide)).trans wf.cursor,(file _ (by decide) (by decide)).trans wf.limit,
      (file _ (by decide) (by decide)).trans wf.scale,(file _ (by decide) (by decide)).trans wf.size,(file _ (by decide) (by decide)).trans wf.head,(file _ (by decide) (by decide)).trans wf.tail,
      fun a=>(qr a).trans (wf.queue a),wf.edits,?_⟩
  intro qq j hj;rw [file _ (by decide) (by decide),banks _ (by decide)];exact wf.text qq j hj
private theorem offer {w k T bg} {c d : BankConfig w} (loc : Label→ℕ) {i h pending} (q : ℕ) (wf : @Ready w k T bg c i h (q+1) pending)
    (act : Dispatch loc c d bg (q+1) i (snapshotJobs k T) (max T.length (2^k)) T.length h (h+pending.length))
    (empty : d.cpu.input=[]) (fit : 0<w) :
    (waiting k T i pending=[] ∧ d.cpu.pc=loc .sweep) ∨ ∃ o i' h' pending',
      waiting k T i pending=o::waiting k T i' pending' ∧ keepsOp false o=true ∧ d.cpu.pc=loc (.jobImage bg) ∧
      (∀ v,JobInput d (feed v o.words) o.words) ∧ Ready k T bg d i' h' q pending' ∧
      i'= (if i<snapshotJobs k T then i+1 else i) ∧ pending'=(if i<snapshotJobs k T then pending else pending.tail) ∧ h'+pending'.length=h+pending.length := by
  have pos : 0<q+1 := by omega
  by_cases sn : i<snapshotJobs k T
  · have no : ¬(0<q+1 ∧ snapshotJobs k T ≤ i ∧ h<h+pending.length) := by omega
    simp only [Dispatch,if_pos sn,if_pos (And.intro pos sn),if_neg no,if_pos (Or.inl (And.intro pos sn) : _ ∨ (0<q+1 ∧ snapshotJobs k T ≤ i ∧ h<h+pending.length))] at act
    obtain ⟨⟨pc,stage⟩,cells,head,cursor,fr⟩:=act
    rw [snapshotHead wf pos] at stage
    have edit : keepsOp false (snapshotJob k T i)=true := by unfold snapshotJob;split <;> rfl
    refine Or.inr ⟨_,i+1,h,pending,moreJobs k T i pending sn,edit,pc,stagedInput edit stage empty fit,?_,by simp [sn],by simp [sn],rfl⟩
    exact evolve wf fr stage.2.2.2.2.2 cursor head rfl (by omega) (fun a=>by rw [cells];exact wf.queue a) wf.edits (fun a=>by rw [cells])
  · have non : snapshotJobs k T-i=0 := by omega
    have waitQ : waiting k T i pending=pending := by simp [waiting,snapshotBatch,non]
    cases pending with
    | nil=>
      left;refine ⟨waitQ,?_⟩
      simp [Dispatch,sn] at act;exact act.1.1
    | cons o os=>
      have yes : 0<q+1 ∧ snapshotJobs k T≤ i ∧ h<h+(o::os).length := by simp;omega
      have no : ¬(0<q+1 ∧ i<snapshotJobs k T) := by omega
      simp only [Dispatch,if_neg sn,if_neg no,if_pos yes,if_pos (Or.inr yes : (0<q+1 ∧ i<snapshotJobs k T) ∨ _)] at act
      obtain ⟨⟨pc,stage⟩,cells,head,cursor,fr⟩:=act
      have front : queueRead c.cells queueBank h=slot w o := by simpa using wf.queue h
      rw [front] at stage
      have edit:=wf.edits o (by simp)
      refine Or.inr ⟨o,i,h+1,os,?_,edit,pc,stagedInput edit stage empty fit,?_,by simp [sn],by simp [sn],by simp;omega⟩
      · rw [waitQ];simp [waiting,snapshotBatch,non]
      · exact evolve wf fr stage.2.2.2.2.2 cursor head (by simp;omega) (by omega) (fun a=>by rw [cells];exact nextQueue wf a) (fun o ho=>wf.edits o (by simp [ho])) (fun a=>by rw [cells,blankOther])
private theorem tick {w} (stage : PhysicalDispatch) (R : Program) (cap slice : ℕ) (ω : ℕ→BitVec w) (k : ℕ) (T : List ℕ) (bg : Fin 3)
    (c : BankConfig w) (i h q : ℕ) (pending : List Op) (wf : Ready k T bg c i h q pending) (pc:c.cpu.pc=address R cap slice .serve)
    (fit: max 2 (max q (max i (max (snapshotJobs k T) (h+pending.length))))<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice
    ∃ t≤29,let d:=bankRun L ω c t;Dispatch loc c d bg q i (snapshotJobs k T) (max T.length (2^k)) T.length h (h+pending.length) ∧
      d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧ ∀ j≤t,(bankRun L ω c j).cells.support.card≤c.cells.support.card+3 := by
  apply stage R cap slice w ω c bg q i _ _ _ h _ pc wf.one wf.zero wf.two wf.three wf.queueOne wf.queueZero wf.bgBank wf.budget wf.cursor wf.limit wf.scale wf.size wf.head wf.tail
  · intro hn;cases pending with
    | nil=>simp at hn
    | cons o os=>
      have val : queueRead c.cells queueBank h=slot w o := by simpa using wf.queue h
      rw [val];have e:=wf.edits o (by simp);cases o <;> simp_all [keepsOp,slot]
  · have sz : max T.length (2^k)≤ snapshotJobs k T := by simp [snapshotJobs]
    omega
private theorem waitingLen (k : ℕ) (T : List ℕ) (i : ℕ) (p : List Op) : (waiting k T i p).length=(snapshotJobs k T-i)+p.length := by simp [waiting,snapshotBatch]
private theorem idle {w k T bg} {c d : BankConfig w} {i h q pending} (loc : Label→ℕ) (wf : @Ready w k T bg c i h q pending) (quiet : q=0 ∨ waiting k T i pending=[]) (act : Dispatch loc c d bg q i (snapshotJobs k T) (max T.length (2^k)) T.length h (h+pending.length)) :
    d.cpu.pc=loc .sweep ∧ Ready k T bg d i h q pending ∧ d.cells=c.cells ∧ ∀r≠Reg.tmp,d.cpu.mem r=c.cpu.mem r := by
  have none : q=0 ∨ (snapshotJobs k T≤ i ∧ pending.length=0) := quiet.imp_right fun h => by have h':=(congrArg List.length h);rw [waitingLen] at h';change _=0 at h';omega
  have nq : ¬(0<q ∧ i<snapshotJobs k T) := by omega
  have ns : ¬(0<q ∧ snapshotJobs k T≤ i ∧ h<h+pending.length) := by omega
  simp only [Dispatch,if_neg nq,if_neg ns,if_neg (not_or_intro nq ns)] at act
  obtain ⟨⟨pc,read⟩,cells,he,cu,fr⟩:=act
  refine ⟨pc,?_,cells,read⟩
  exact evolve wf fr ((read _ (by decide)).trans wf.budget) cu he rfl le_rfl (fun a=>by rw [cells];exact wf.queue a) wf.edits (fun a=>by rw [cells])
private theorem runAdd {w} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_;rw [Nat.add_comm,Function.iterate_add_apply];rfl
private theorem spaceAppend {w} {L} {ω : ℕ→BitVec w} {c : BankConfig w} {a b B : ℕ}
    (left : ∀j≤a,(bankRun L ω c j).cells.support.card≤B) (right : ∀j≤b,(bankRun L ω (bankRun L ω c a) j).cells.support.card≤B) :
    ∀j≤a+b,(bankRun L ω c j).cells.support.card≤B := by
  intro j hj;by_cases le : j≤a
  · exact left j le
  · have eq:j=a+(j-a) := by omega
    rw [eq,runAdd];exact right _ (by omega)
private theorem collect {w} (stage : PhysicalDispatch) (R : Program) (cap slice : ℕ) (ω : ℕ→BitVec w) (k : ℕ) (T : List ℕ) (bg : Fin 3)
    (plan : List Op) (P : List Op→BankConfig w→Prop) (J B : ℕ) (jobs : JobReturns (program R cap slice) (address R cap slice) ω bg J B plan P)
    (q : ℕ) (prior : List Op) (c : BankConfig w) (i h : ℕ) (pending : List Op) (wf : Ready k T bg c i h q pending) (pc:c.cpu.pc=address R cap slice .serve)
    (fit: max 2 (max q (max i (max (snapshotJobs k T) (h+pending.length))))<2^(w-1)) (good : P prior c) (empty : c.cpu.input=[]) (space : c.cells.support.card≤B)
    (admitted : prior++(waiting k T i pending).take q <+: plan) :
    let L:=program R cap slice;let loc:=address R cap slice;let tasks:=waiting k T i pending
    let sn:=min q (snapshotJobs k T-i);let count:=min q tasks.length
    ∃ t≤(29+J)*count+29,let d:=bankRun L ω c t;d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧
      Ready k T bg d (i+sn) (h+min (q-sn) pending.length) (q-count) (pending.drop (q-sn)) ∧
      (∃ start,P (prior++tasks.take q) start ∧ d.cells=start.cells ∧ d.cpu.coinPos=start.cpu.coinPos ∧ d.cpu.input=start.cpu.input ∧ d.cpu.output=start.cpu.output ∧ ∀ r≠Reg.tmp,d.cpu.mem r=start.cpu.mem r) ∧
      ∀ j≤t,(bankRun L ω c j).cells.support.card≤B+3 := by
  intro L loc tasks sn count
  obtain ⟨b,hb,act,inp,out,coins,sp⟩:=tick stage R cap slice ω k T bg c i h q pending wf pc fit
  let d1:=bankRun L ω c b
  have preSpace : ∀j≤b,(bankRun L ω c j).cells.support.card≤B+3 := fun j hj=>(sp j hj).trans (by omega)
  by_cases quiet:q=0 ∨ tasks=[]
  · obtain ⟨sweep,wf1,c1,fr⟩:=idle loc wf quiet act
    have noWork : count=0 ∧ sn=0 ∧ min (q-sn) pending.length=0 ∧ pending.drop (q-sn)=pending ∧ tasks.take q=[] := by
      rcases quiet with z|finish
      · subst q;simp [count,sn]
      · have en:=congrArg List.length finish;change (waiting k T i pending).length=0 at en;rw [waitingLen] at en
        have enP : pending=[] := List.length_eq_zero_iff.mp (by omega)
        simp [count,sn,finish,enP,show snapshotJobs k T-i=0 by omega]
    obtain ⟨nc,ns,np,dp,dt⟩:=noWork
    refine ⟨b,by rw [nc];omega,sweep,inp.trans empty,out,?_,?_,preSpace⟩
    · rw [np,dp,nc,ns,Nat.add_zero,Nat.add_zero,Nat.sub_zero];exact wf1
    · rw [dt,List.append_nil];exact ⟨c,good,c1,coins,inp,out,fr⟩
  · cases q with
    | zero=>exact False.elim (quiet (Or.inl rfl))
    | succ q=>
      rcases offer loc q wf act (inp.trans empty) (by cases w <;> simp_all) with quiet2|⟨o,j,h',os,rest,ed,pj,hdr,wf1,cj,osEq,tailEq⟩
      · exact False.elim (quiet (Or.inr quiet2.1))
      · have planTail : (prior++[o])++(waiting k T j os).take q <+: plan := by
          change prior++tasks.take (q+1) <+: plan at admitted
          change tasks=o::waiting k T j os at rest
          simpa [rest,List.append_assoc] using admitted
        have planHead : prior++[o] <+: plan := (List.prefix_append _ _).trans planTail
        obtain ⟨v,hv,ps,good2,inp2,out2,file,one,zero,banks,space2,interval2⟩:=jobs prior c d1 o planHead good pc ⟨b,hb,rfl⟩ ⟨_,_,_,_,_,_,_,act⟩ inp out coins pj ed hdr
        let d2:=bankRun L ω d1 v
        have wf2 := transport wf1 file one zero banks
        have jf : j≤ max i (snapshotJobs k T) := by rw [cj];split <;> omega
        have newFit : max 2 (max q (max j (max (snapshotJobs k T) (h'+os.length))))<2^(w-1) := by omega
        obtain ⟨u,hu,pend,empEnd,outEnd,readyEnd,invEnd,spEnd⟩:=collect stage R cap slice ω k T bg plan P J B jobs q (prior++[o]) d2 j h' os wf2 ps newFit good2 (inp2.trans (inp.trans empty)) space2 planTail
        let restTasks:=waiting k T j os
        have rem : tasks=o::restTasks := rest
        have num : count=min q restTasks.length+1 := by dsimp [count];rw [rem,List.length_cons];omega
        refine ⟨b+(v+u),?_,?_⟩
        · rw [num,Nat.mul_add,Nat.mul_one];change u≤ (29+J)*min q restTasks.length+29 at hu;omega
        · dsimp only;rw [runAdd,runAdd];refine ⟨pend,empEnd,outEnd.trans (out2.trans out),?_,?_,?_⟩
          · change Ready k T bg _ (j+min q (snapshotJobs k T-j)) (h'+min (q-min q (snapshotJobs k T-j)) os.length) (q-min q restTasks.length) (os.drop (q-min q (snapshotJobs k T-j))) at readyEnd
            have qn : q+1-count=q-min q restTasks.length := by omega
            rw [qn]
            by_cases yes : i<snapshotJobs k T
            · simp only [if_pos yes] at cj osEq;subst j;subst os
              have hEq : h'=h := by omega
              have sEq : sn=min q (snapshotJobs k T-(i+1))+1 := by dsimp [sn];omega
              simpa only [hEq,sEq,Nat.add_assoc,Nat.add_comm 1,Nat.add_sub_add_right] using readyEnd
            · simp only [if_neg yes] at cj osEq;subst j
              have sn0 : sn=0 := by dsimp [sn];omega
              have rem0 : snapshotJobs k T-i=0 := by omega
              rw [sn0,Nat.add_zero,Nat.sub_zero]
              cases pending with
              | nil=>simp [tasks,waiting,snapshotBatch,rem0] at rem
              | cons x xs=>simp only [List.tail_cons] at osEq;subst os
                           have hEq:h'=h+1 := by simp at tailEq;omega
                           have numEq:h+min (q+1) (x::xs).length=h'+min q xs.length := by simp;omega
                           rw [numEq,List.drop_succ_cons];simpa [rem0] using readyEnd
          · simpa [rem,List.append_assoc] using invEnd
          · exact spaceAppend preSpace (spaceAppend interval2 spEnd)
termination_by q
private theorem takeIssue (k : ℕ) (T : List ℕ) (z : DeferredQueue) (q : ℕ) (arrivals : List Op) :
    (waiting k T z.cursor (z.edits++arrivals)).take q=z.issue k T q arrivals := by
  have sub : q-(snapshotJobs k T-z.cursor)=q-min q (snapshotJobs k T-z.cursor) := by omega
  simp only [waiting,DeferredQueue.issue,DeferredQueue.fromSnapshot,snapshotBatch,List.take_append,←List.map_take,List.take_range,List.length_map,List.length_range,sub]

theorem solution :
    (∀ (w : ℕ) (d : BankConfig w) (source : Config w) (a span : ℕ) (T : List ℕ),
      (∀ j,d.cells (snapshotBank,j)=source.mem j) → d.cpu.mem Reg.nextText=BitVec.ofNat w a →
      ScanSlot source a span (T.map TextScan.emit) → a+2*T.length+2<2^w → ∀ j<T.length,
      d.cells (snapshotBank,(d.cpu.mem Reg.nextText+BitVec.ofNat w (2*j+2)).toNat)=BitVec.ofNat w (T[j]?.getD 0)) ∧
    (ServiceBatch.PhysicalDispatch → ∀ (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (k : ℕ) (T : List ℕ) (bg : Fin 3)
      (plan : List Op) (P : List Op→BankConfig w→Prop) (J B : ℕ),let L:=program R cap slice;let loc:=address R cap slice
      ServiceBatch.JobReturns L loc ω bg J B plan P → ∀ (q h : ℕ) (z : DeferredQueue) (arrivals prior : List Op) (c : BankConfig w),
      ServiceBatch.Ready k T bg c z.cursor h q (z.edits++arrivals) → c.cpu.pc=loc .serve →
      max 2 (max q (max z.cursor (max (snapshotJobs k T) (h+(z.edits++arrivals).length))))<2^(w-1) →
      P prior c → c.cpu.input=[] → c.cells.support.card≤B → prior++z.issue k T q arrivals <+: plan →
      let issued:=z.issue k T q arrivals;let next:=z.next (snapshotJobs k T) q arrivals
      ∃ t≤(29+J)*issued.length+29,let d:=bankRun L ω c t;d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧
        ServiceBatch.Ready k T bg d next.cursor (h+((z.edits++arrivals).length-next.edits.length)) (q-issued.length) next.edits ∧
        (∃ start,P (prior++issued) start ∧ d.cells=start.cells ∧ d.cpu.coinPos=start.cpu.coinPos ∧ d.cpu.input=start.cpu.input ∧ d.cpu.output=start.cpu.output ∧ ∀ r≠Reg.tmp,d.cpu.mem r=start.cpu.mem r) ∧
        ∀ j≤t,(bankRun L ω c j).cells.support.card≤B+3) := by
  constructor
  · intro w d source a span T mem ptr arr fit j hj
    rw [ptr,BitVec.ofNat_add_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),mem];exact wordAt a source span j hj arr
  · intro stage R cap slice w ω k T bg plan P J B L loc jobs q h z arrivals prior c wf pc fit inv empty space planOK issued next
    let pending:=z.edits++arrivals;let tasks:=waiting k T z.cursor pending;let sn:=min q (snapshotJobs k T-z.cursor)
    have take : tasks.take q=issued := takeIssue k T z q arrivals
    have count : min q tasks.length=issued.length := by simpa using congrArg List.length take
    obtain ⟨t,ht,p,i,o,r,iv,sp⟩:=collect stage R cap slice ω k T bg plan P J B jobs q prior c z.cursor h pending wf pc fit inv empty space (by change prior++tasks.take q <+: plan;rw [take];exact planOK)
    refine ⟨t,by rwa [←count],p,i,o,?_,by rwa [←take],sp⟩
    change Ready k T bg _ (z.cursor+sn) (h+(pending.length-(pending.drop (q-sn)).length)) (q-issued.length) (pending.drop (q-sn))
    rw [←count,List.length_drop,show pending.length-(pending.length-(q-sn))=min (q-sn) pending.length by omega];exact r
