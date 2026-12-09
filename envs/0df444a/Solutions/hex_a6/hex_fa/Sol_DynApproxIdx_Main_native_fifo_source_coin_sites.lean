-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_source_coin_sites
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:24:11.335518+00:00
-- url     : https://prove2.me/submissions/213436c6-de4f-4cd9-a0a0-3083a4aaa34e

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def Coinless (xs : BankProgram) : Prop:=∀ d,.core (.coin d)∉xs
private theorem bareData (o : BankDataOp) (b : ℕ) : Coinless (o.block b) := by
  intro d
  cases o with
  | binary cmd i j k=>cases cmd <;>simp [BankDataOp.block,BankALU.code]
  | _=>simp [BankDataOp.block]
private theorem pieceCoin (o : VirtualStep) (b p : ℕ) (ret : ℕ→ℕ) (blocked stuck : ℕ) (ready expose : Bool) (i d : ℕ) :
    (o.block b p ret blocked stuck ready expose)[i]?.getD (.core .halt)=.core (.coin d) ↔
    i=0 ∧ d=0 ∧ ∃ x,o=.coin x := by
  constructor
  · intro h
    have read:(o.block b p ret blocked stuck ready expose)[i]?=some (.core (.coin d)) := by
      cases hv:(o.block b p ret blocked stuck ready expose)[i]? with
      | none=>rw [hv] at h;cases h
      | some v=>rw [hv] at h;exact congrArg some h
    have present:=List.mem_of_getElem? read
    cases o with
    | data x=>simp [VirtualStep.block] at present;exact (bareData x b d present).elim
    | branch | jump | halt | outside=>simp [VirtualStep.block] at present
    | input=>cases ready <;>simp [VirtualStep.block] at present
    | output=>cases expose <;>simp [VirtualStep.block] at present
    | coin x=>
      have dst:d=0:=by simpa [VirtualStep.block] using present
      cases i with
      | zero=>exact ⟨rfl,dst,x,rfl⟩
      | succ i=>
        simp only [VirtualStep.block,List.getElem?_cons_succ] at read
        have impossible:=List.mem_of_getElem? read
        simp at impossible
  · rintro ⟨rfl,rfl,x,rfl⟩;rfl

private theorem decodeCoin (raw : Option Instr) (x : ℕ) : VirtualStep.decode raw=.coin x ↔ raw=some (.coin x) := by
  cases raw with
  | none=>simp [VirtualStep.decode]
  | some instr=>cases instr <;>simp [VirtualStep.decode]

private theorem slotCoin (α : CoroutineLayout) (R : Program) (p i d : ℕ) :
    α.slot R p i=.core (.coin d) ↔ i=1 ∧ d=0 ∧ ∃ x,R[p]?=some (.coin x) := by
  constructor
  · intro h
    unfold CoroutineLayout.slot at h
    split at h
    · cases h
    · rename_i nz
      split at h
      · obtain ⟨indices,reg,x,hx⟩:=(pieceCoin _ _ _ _ _ _ _ _ _ _).1 h
        exact ⟨by omega,reg,x,(decodeCoin _ _).1 hx⟩
      · repeat' first | split at h | cases h
  · rintro ⟨rfl,rfl,x,h⟩
    simp [CoroutineLayout.slot,h,VirtualStep.decode,VirtualStep.block]

private theorem imageCoin (α : CoroutineLayout) (R : Program) (j d : ℕ) :
    (α.code R)[j]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ p x,R[p]?=some (.coin x) ∧ j=R.length+1+16*p+1 := by
  have size:(α.code R).length=R.length+1+16*R.length:=by simp [CoroutineLayout.code]
  constructor
  · intro h
    have bound: j<R.length+1+16*R.length:=size▸(List.getElem?_eq_some_iff.mp h).choose
    simp only [CoroutineLayout.code,List.getElem?_ofFn,dif_pos bound,Option.some.injEq] at h
    split at h
    · cases h
    · rename_i lower
      split at h
      · cases h
      · rename_i diff
        obtain ⟨off,dst,x,hx⟩:=(slotCoin _ _ _ _ _).1 h
        refine ⟨dst,_,x,hx,?_⟩
        have ar:=Nat.div_add_mod (j-R.length-1) 16
        omega
  · rintro ⟨rfl,p,x,atP,rfl⟩
    have hp:p<R.length:=(List.getElem?_eq_some_iff.mp atP).choose
    have inRange:R.length+1+16*p+1 < R.length+1+16*R.length:=by omega
    simp only [CoroutineLayout.code,List.getElem?_ofFn,dif_pos inRange,Option.some.injEq]
    rw [if_neg (by omega),if_neg (by omega)]
    apply (slotCoin _ _ _ _ _).2
    refine ⟨by omega,rfl,x,?_⟩
    rw [show (R.length+1+16*p+1-R.length-1)/16=p by omega];exact atP

private theorem preSilent (θ : JobLayout) (n : ℕ) : Coinless (θ.pre n) := by
  intro d;simp [JobLayout.pre,replayPayload]
private theorem jobImageCoin (θ : JobLayout) (R : Program) (j d : ℕ) :
    (θ.code R)[j]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ (ready : Bool) (p x : ℕ), R[p]?=some (.coin x) ∧
      j=16+(if ready then R.length+1+16*R.length else 0)+R.length+1+16*p+1 := by
  let n:=R.length
  let size:=n+1+16*n
  have lp:(θ.pre n).length=16:=rfl
  have li (ready : Bool):((θ.image n ready).code R).length=size:=by simp [CoroutineLayout.code,size,n]
  have splitIndex : (θ.code R)[j]? = if j<16 then (θ.pre n)[j]? else
      if j<16+size then ((θ.image n false).code R)[j-16]? else ((θ.image n true).code R)[j-(16+size)]? := by
    change (θ.pre n++(θ.image n false).code R++(θ.image n true).code R)[j]?=_
    simp only [List.getElem?_append,List.length_append,lp,li]
    by_cases h:j<16
    · simp [h,show j<16+size by omega]
    · by_cases hc:j<16+size <;>simp [h,hc]
  rw [splitIndex]
  constructor
  · intro h
    split at h
    · exact (preSilent θ n d (List.mem_of_getElem? h)).elim
    · rename_i mid
      split at h
      · obtain ⟨dst,p,x,hp,atj⟩:=(imageCoin _ _ _ _).1 h
        refine ⟨dst,false,p,x,hp,?_⟩;simp only [Bool.false_eq_true,if_false,Nat.add_zero];omega
      · obtain ⟨dst,p,x,hp,atj⟩:=(imageCoin _ _ _ _).1 h
        refine ⟨dst,true,p,x,hp,?_⟩;simp only [if_true];dsimp [size,n] at *;omega
  · rintro ⟨rfl,ready,p,x,hp,rfl⟩
    have pbound:p<n:=(List.getElem?_eq_some_iff.mp hp).choose
    cases ready with
    | false=>
      simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rw [if_neg (by omega), if_pos (by dsimp [size,n] at *;omega)]
      apply (imageCoin _ _ _ _).2;exact ⟨rfl,p,x,hp,by omega⟩
    | true=>
      simp only [if_true]
      rw [if_neg (by omega),if_neg (by dsimp [size,n] at *;omega)]
      apply (imageCoin _ _ _ _).2;exact ⟨rfl,p,x,hp,by dsimp [size,n];omega⟩
@[simp] private theorem noNil : Coinless [] :=by intro d;simp
@[simp] private theorem noCons (x : BankInstr) (xs : BankProgram) : Coinless (x::xs) ↔ (∀d,x≠.core (.coin d)) ∧ Coinless xs := by
  constructor
  · intro h;exact ⟨fun d e=>h d (by simp [e]),fun d e=>h d (by simp [e])⟩
  · rintro ⟨a,b⟩ d hit;rcases List.mem_cons.mp hit with same|tail
    · exact a d same.symm
    · exact b d tail
@[simp] private theorem noAppend (x y : BankProgram) : Coinless (x++y) ↔ Coinless x ∧ Coinless y :=by
  unfold Coinless;simp [List.mem_append,not_or,forall_and]
private theorem flatNo {α : Type} (xs : List α) (f : α→BankProgram) (h:∀i∈xs,Coinless (f i)) : Coinless (xs.flatMap f):=by
  intro d hit;obtain ⟨i,hi,hx⟩:=List.mem_flatMap.mp hit;exact h i hi d hx
@[simp] private theorem noLoad (d n : ℕ) : Coinless (loadNat d n) := by
  rw [loadNat,noCons];refine ⟨?_,flatNo _ _ ?_⟩
  · intro j h;cases h
  · intro i _;split <;>simp [inc]
@[simp] private theorem noMark (d n : ℕ) : Coinless (mark d n):=by
  intro j hit;obtain ⟨i,_,h⟩:=List.mem_map.mp hit;split at h <;>cases h
@[simp] private theorem noPick (r : ℕ) (loc : Label→ℕ) (image : Fin 3→Label) : Coinless (choose r loc image) :=by
  simp [choose,neg,dec,jump]
@[simp] private theorem noShift (xs : BankProgram) (base : ℕ) (h:Coinless xs) : Coinless (xs.map (BankInstr.offsetRegs base)) := by
  intro d hit;obtain ⟨i,hi,e⟩:=List.mem_map.mp hit
  cases i with
  | core cmd=>cases cmd with
    | coin q=>exact h q hi
    | _=>cases e
  | _=>cases e
private def silentSeed : Instr→Bool
  | .coin _ => false
  | _ => true
private theorem seedProof : seededSnapshot.all silentSeed=true:=by decide
private theorem workerSilent (α : CoroutineLayout) : Coinless (α.code seededSnapshot) := by
  intro d hit;obtain ⟨j,hj⟩:=List.getElem?_of_mem hit
  obtain ⟨_,p,x,yes,_⟩:=(imageCoin α seededSnapshot j d).1 hj
  have contra:=List.all_eq_true.mp seedProof _ (List.mem_of_getElem? yes)
  cases contra

private def imageLabel (mode b : Fin 3) : Label := if mode=0 then .liveImage b else if mode=1 then .initImage b else .jobImage b
private def modeOf : Label→Option (Fin 3×Fin 3)
  | .liveImage b=>some (0,b) | .initImage b=>some (1,b) | .jobImage b=>some (2,b) | _=>none
private theorem otherBlocksSilent (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (l : Label)
    (h:modeOf l=none) : Coinless (block R cap slice loc l) := by
  cases l with
  | workerImage=>exact workerSilent _
  | liveImage | initImage | jobImage=>cases h
  | _=>simp [block,replayIngress,phaseClockCode,retirementBankCode,leafPrefix,writeNext,popQueue,pushQueue,
         queuePop,queuePush,bgToJob,jobToBg,swapRegs,virtualWord,neg,jump,inc,dec,clear,NativeFIFO.copy,
         BankInstr.offsetRegs,Instr.offsetRegs]
private def offset (xs : List Label) (f : Label→BankProgram) (l : Label) :=
  ((xs.takeWhile (fun x=>decide (x≠l))).map (fun x=>(f x).length)).sum
private theorem offsetHead (x : Label) (xs : List Label) (f : Label→BankProgram) : offset (x::xs) f x=0:=by simp [offset]
private theorem offsetTail (x y : Label) (xs : List Label) (f : Label→BankProgram) (diff:x≠y) :
    offset (x::xs) f y=(f x).length+offset xs f y:=by simp [offset,diff]
private theorem locate (xs : List Label) (f : Label→BankProgram) (nodup:xs.Nodup) (pc : ℕ) (inRange:pc<(xs.flatMap f).length) :
    ∃ l∈xs, ∃ i<(f l).length,pc=offset xs f l+i := by
  induction xs generalizing pc with
  | nil=>simp at inRange
  | cons x xs ih=>
    by_cases first:pc<(f x).length
    · exact ⟨x,by simp,pc,first,by rw [offsetHead,Nat.zero_add]⟩
    · have range:pc-(f x).length<(xs.flatMap f).length:=by simp only [List.flatMap_cons,List.length_append] at inRange;omega
      obtain ⟨l,hl,i,hi,place⟩:=ih (List.nodup_cons.mp nodup).2 (pc-(f x).length) range
      have diff:x≠l:=by intro e;exact (List.nodup_cons.mp nodup).1 (e▸hl)
      exact ⟨l,List.mem_cons_of_mem _ hl,i,hi,by rw [offsetTail _ _ _ _ diff];omega⟩
private theorem ownerUnique (xs : List Label) (f : Label→BankProgram) (a b : Label) (ha:a∈xs) (hb:b∈xs)
    (pc : ℕ) (alo : offset xs f a ≤ pc) (ahi : pc<offset xs f a+(f a).length)
    (blo : offset xs f b ≤ pc) (bhi : pc<offset xs f b+(f b).length) :a=b := by
  induction xs generalizing pc with
  | nil=>simp at ha
  | cons x xs ih=>
    by_cases sa:x=a <;>by_cases sb:x=b
    · exact sa.symm.trans sb
    · subst a;rw [offsetHead,Nat.zero_add] at ahi;rw [offsetTail _ _ _ _ sb] at blo;omega
    · subst b;rw [offsetHead,Nat.zero_add] at bhi;rw [offsetTail _ _ _ _ sa] at alo;omega
    · rw [offsetTail _ _ _ _ sa] at alo ahi;rw [offsetTail _ _ _ _ sb] at blo bhi
      apply ih ((List.mem_cons.mp ha).resolve_left (Ne.symm sa)) ((List.mem_cons.mp hb).resolve_left (Ne.symm sb)) (pc-(f x).length) <;>omega

private theorem labelMembership (l : Label) : l∈labels := by
  cases l <;> first | decide | (rename_i b; fin_cases b <;> decide)
private theorem uniqueLabels : labels.Nodup := by decide
private theorem blockSize (R : Program) (cap initSteps : ℕ) (left right : Label→ℕ) (l : Label) :
    (block R cap initSteps left l).length=(block R cap initSteps right l).length := by
  cases l <;> simp [block,choose,sourceLayout,JobLayout.code,JobLayout.pre,CoroutineLayout.code,
    replayIngress,replayPayload,retirementBankCode,phaseClockCode]
private theorem computeAddresses (xs : List Label) (f : Label→ℕ) (n : ℕ) (l : Label) (nodup : xs.Nodup) (inside : l∈xs) :
    (labelOffsets (xs.map fun y=>(y,f y)) n).lookup l=some (n+((xs.takeWhile (fun x=>decide (x≠l))).map f).sum) := by
  induction xs generalizing n with
  | nil => simp at inside
  | cons x xs ih =>
    obtain ⟨xout,noTail⟩:=List.nodup_cons.mp nodup
    by_cases same:l=x
    · subst l; simp [labelOffsets,List.lookup]
    · have htail : l∈xs := (List.mem_cons.mp inside).resolve_left same
      have keyFalse : (l==x)=false := by change decide (l=x)=false; simp [same]
      simp [labelOffsets,List.lookup,keyFalse,Ne.symm same,ih _ noTail htail,Nat.add_assoc]


private theorem labelLocation (R : Program) (cap slice : ℕ) (l : Label) :
    let loc:=address R cap slice;loc l=offset labels (block R cap slice loc) l := by
  let loc:=address R cap slice
  let len:=fun k=>(block R cap slice (fun _=>0) k).length
  have pos : loc l=((labels.takeWhile (fun x=>decide (x≠l))).map len).sum := by
    have result:=computeAddresses labels len 0 l uniqueLabels (labelMembership l)
    change ((labelOffsets (labels.map fun x=>(x,len x)) 0).lookup l).getD 0=_
    rw [result];simp
  have share:len=fun k=>(block R cap slice loc k).length:=funext (fun k=>blockSize R cap slice _ loc k)
  rw [share] at pos;exact pos
private def localSite (n : ℕ) (ready : Bool) (p : ℕ) :=16+(if ready then n+1+16*n else 0)+n+1+16*p+1
private theorem atImage (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (mode b : Fin 3) (j d : ℕ) :
  (block R cap slice loc (imageLabel mode b))[j]?=some (.core (.coin d)) ↔ d=0 ∧
  ∃ (ready : Bool) (p x : ℕ), R[p]?=some (.coin x) ∧ j=localSite R.length ready p := by
  fin_cases mode <;>exact jobImageCoin _ _ _ _
private theorem whichMode (l : Label) (m b : Fin 3) (h:modeOf l=some (m,b)) : l=imageLabel m b := by
  cases l <;>simp [modeOf] at h <;>obtain ⟨rfl,rfl⟩:=h <;>rfl
private theorem disjointCode (R : Program) (cap slice : ℕ) (a b : Label) (pc : ℕ) :
    let loc:=address R cap slice;let f:=block R cap slice loc;
    loc a ≤ pc → pc < loc a+(f a).length → loc b ≤ pc → pc < loc b+(f b).length → a=b := by
  let loc:=address R cap slice;let f:=block R cap slice loc
  intro _ _ al ah bl bh
  have atA:loc a=offset labels f a:=labelLocation R cap slice a
  have atB:loc b=offset labels f b:=labelLocation R cap slice b
  exact ownerUnique labels f a b (labelMembership a) (labelMembership b) pc (atA▸al) (atA▸ah) (atB▸bl) (atB▸bh)
private theorem correctLane (R : Program) (cap slice : ℕ) (mode b : Fin 3) (pc : ℕ) :
    let loc:=address R cap slice;let l:=imageLabel mode b;
    loc l ≤ pc → pc < loc l+(block R cap slice loc l).length →
    ∀ k σ op,laneAt R cap slice k σ op pc=(if mode=0 then (liveScript k σ op).tag else (backgroundScript k σ op).tag) := by
  let loc:=address R cap slice
  intro _ l lo hi k σ op
  by_cases live:mode=0
  · subst mode
    have there:∃ x : Fin 3,loc (.liveImage x) ≤ pc ∧ pc<loc (.liveImage x)+(block R cap slice loc (.liveImage x)).length:=⟨b,lo,hi⟩
    simp [laneAt,there,loc] at *
  · have no:¬∃ x : Fin 3,loc (.liveImage x) ≤ pc ∧ pc<loc (.liveImage x)+(block R cap slice loc (.liveImage x)).length := by
      rintro ⟨x,al,ah⟩
      have same:=disjointCode R cap slice l (.liveImage x) pc lo hi al ah
      change imageLabel mode b=.liveImage x at same
      fin_cases mode <;> simp [imageLabel] at same live
    change (if (∃ x : Fin 3,loc (.liveImage x) ≤ pc ∧ pc<loc (.liveImage x)+(block R cap slice loc (.liveImage x)).length) then _ else _)=_
    rw [if_neg no,if_neg live]

theorem solution (linked : LinkedProgramSpec) (R : Program) (cap slice : ℕ) :
    let L:=program R cap slice;let loc:=address R cap slice;
    let label:=fun (mode b : Fin 3)=>if mode=0 then Label.liveImage b else if mode=1 then .initImage b else .jobImage b;
    let site:=fun (mode b : Fin 3) (ready : Bool) (p : ℕ)=>loc (label mode b)+
      (16+(if ready then R.length+1+16*R.length else 0)+R.length+1+16*p+1);
    (∀ pc d,L[pc]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ (mode b : Fin 3) (ready : Bool) (p x : ℕ),
      R[p]?=some (.coin x) ∧ pc=site mode b ready p) ∧
    ∀ (mode b : Fin 3) (ready : Bool) (p x : ℕ),R[p]?=some (.coin x) → ∀ k σ op,
      laneAt R cap slice k σ op (site mode b ready p)=(if mode=0 then (liveScript k σ op).tag else (backgroundScript k σ op).tag) := by
  let loc:=address R cap slice;let L:=program R cap slice
  let f:=block R cap slice loc
  let site:=fun mode b ready p=>loc (imageLabel mode b)+localSite R.length ready p
  have atLabel : ∀ l i,i<(f l).length → L[loc l+i]?=(f l)[i]? := (linked R cap slice).2
  have inner (mode b : Fin 3) (ready : Bool) (p x : ℕ) (source:R[p]?=some (.coin x)) :
      localSite R.length ready p<(f (imageLabel mode b)).length ∧
      (f (imageLabel mode b))[localSite R.length ready p]?=some (.core (.coin 0)) := by
    have h:=(atImage R cap slice loc mode b (localSite R.length ready p) 0).2 ⟨rfl,ready,p,x,source,rfl⟩
    exact ⟨(List.getElem?_eq_some_iff.mp h).choose,h⟩
  dsimp only
  constructor
  · intro pc d
    change L[pc]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ (mode b : Fin 3) (ready : Bool) (p x : ℕ),R[p]?=some (.coin x) ∧ pc=site mode b ready p
    constructor
    · intro atPC
      have size:pc<(labels.flatMap f).length:=(List.getElem?_eq_some_iff.mp atPC).choose
      obtain ⟨l,_,i,hi,place⟩:=locate labels f uniqueLabels pc size
      have pos:loc l=offset labels f l:=labelLocation R cap slice l
      rw [←pos] at place
      have value:(f l)[i]?=some (.core (.coin d)) := by rw [←atLabel l i hi,←place];exact atPC
      cases role:modeOf l with
      | none=>exact (otherBlocksSilent R cap slice loc l role d (List.mem_of_getElem? value)).elim
      | some tup=>
        obtain ⟨mode,b⟩:=tup;have il:=whichMode l mode b role;subst l
        obtain ⟨dst,ready,p,x,src,offsetI⟩:=(atImage R cap slice loc mode b i d).1 value
        exact ⟨dst,mode,b,ready,p,x,src,place.trans (congrArg (fun z=>loc (imageLabel mode b)+z) offsetI)⟩
    · rintro ⟨rfl,mode,b,ready,p,x,source,rfl⟩
      obtain ⟨bound,index⟩:=inner mode b ready p x source
      exact (atLabel _ _ bound).trans index
  · intro mode b ready p x source
    obtain ⟨size,_⟩:=inner mode b ready p x source
    apply correctLane R cap slice mode b (site mode b ready p)
    · exact Nat.le_add_right _ _
    · exact Nat.add_lt_add_left size _
