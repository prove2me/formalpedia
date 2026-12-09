-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_boundary_bank_budgets
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:21:58.175725+00:00
-- url     : https://prove2.me/submissions/4ff70cb0-fc5e-4a6d-baf9-4d55533e8cf3

import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary
import Theorems.hex_0e.hex_fc.Thm_DynApproxIdx_Main_online_fifo_controller
import Theorems.hex_c6.hex_6e.Thm_DynApproxIdx_Main_native_fifo_seven_bank_accounting
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1500000
private theorem key {w b i : ℕ} (u : BankConfig w) : i∈bankKeys u b ↔ u.cells (b,i)≠0:=by
  unfold bankKeys;simp [Finset.mem_image,Prod.exists,Finsupp.mem_support_iff]
private theorem occupancy {w : ℕ} (u : BankConfig w) (b : ℕ) (x : Config w) (data : ∀ i,u.cells (b,i)=x.mem i) :
    usedCells x=((bankKeys u b).card:ℕ∞):=by
  let keys:=bankKeys u b
  have same:{i:ℕ | x.mem i≠0}=(keys:Set ℕ):=by
    ext i;change (x.mem i≠0) ↔ i∈bankKeys u b;rw [key,data]
  unfold usedCells;rw [same,Set.encard_coe_eq_coe_finsetCard]
private theorem appendState {w : ℕ} (R : Program) (η : ℕ→BitVec w) (start : Option (Config w)) (xs ys : List (List ℕ)) :
    stateFrom R η start (xs++ys)=stateFrom R η (stateFrom R η start xs) ys :=by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (complete R η (feed c x))
private theorem completingRun {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s y : Config w) (done:complete R η s=some y) :
    ∃ n : ℕ,(n:ℕ∞) ≤ time R η s ∧ y=run R η s n:=by
  classical
  by_cases hit:∃ j,IsCompleted R (run R η s j)
  · refine ⟨Nat.find hit,?_,?_⟩
    · unfold time;refine le_iInf fun n=>le_iInf fun h=>?_ ;exact_mod_cast Nat.find_min' hit h
    · unfold complete at done;rw [dif_pos hit] at done;exact (Option.some.inj done).symm
  · simp [complete,hit] at done
private theorem reachedJob {w : ℕ} (R : Program) (η : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (feasible:i ≤ ops.length) (y : Config w) (rep:stateAt R η inp ops i=some y) :
    ∃ st,opStart R η inp ops i=some st ∧ ∃ n : ℕ,(n:ℕ∞) ≤ time R η st ∧ y=run R η st n:=by
  cases i with
  | zero=>
    have eq:stateAt R η inp ops 0=complete R η (initConfig w inp):=by
      unfold stateAt;rw [List.take_zero];cases complete R η (initConfig w inp) <;>rfl
    rw [eq] at rep;exact ⟨_,rfl,completingRun _ _ _ _ rep⟩
  | succ i=>
    have bound:i<ops.length:=by omega
    let o:=ops[i]
    have fetch:ops[i]?=some o:=List.getElem?_eq_getElem bound
    have after:stateAt R η inp ops (i+1)=(stateAt R η inp ops i).bind (fun x=>complete R η (feed x o)):=by
      unfold stateAt;rw [List.take_succ_eq_append_getElem bound,appendState]
      have val:= (List.getElem?_eq_some_iff.mp fetch).2;rw [val]
      cases stateFrom R η (complete R η (initConfig w inp)) (ops.take i) with
      | none=>rfl
      | some x=>simp only [Option.bind_some,stateFrom];cases complete R η (feed x o) <;>rfl
    rw [after] at rep
    cases prior:stateAt R η inp ops i with
    | none=>simp [prior] at rep
    | some x=>rw [prior,Option.bind_some] at rep;exact ⟨_,by simp [opStart,prior,fetch],completingRun _ _ _ _ rep⟩


private theorem splitBank {w} (c:BankConfig w) (b:ℕ) :
    (bankKeys c b).card+otherBankCells c b=c.cells.support.card:=by
  unfold bankKeys otherBankCells
  rw [Finset.card_image_of_injOn];exact Finset.card_filter_add_card_filter_not _
  intro x hx y hy same
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) same

private theorem floorOcc {w : ℕ} (u:BankConfig w) (b:Fin 3) (x:Config w) (S:ℝ)
    (data:∀j,u.cells (b.val,j)=x.mem j) (cost:LeReal (usedCells x) S) : (bankKeys u b.val).card≤⌊S⌋₊:=by
  obtain ⟨z,mem,le⟩:=cost
  rw [occupancy u b.val x data] at mem
  have eq:(bankKeys u b.val).card=z:=by exact_mod_cast mem
  exact eq ▸ Nat.le_floor le
private theorem budgetPrefix {w} (R:Program) (η:ℕ→BitVec w) (k s:ℕ) (ops pre:List Op) (sub:pre<+:ops) (x:Config w)
    (atX:stateAt R η [k,s] (pre.map Op.words) pre.length=some x) (S:ℝ) (cost:SourceJobCells R η k s ops S) :
    LeReal (usedCells x) S:=by
  obtain ⟨rest,eq⟩:=sub
  have endX:stateAt R η [k,s] (ops.map Op.words) pre.length=some x:=by rw [←eq];simpa [stateAt,List.take_of_length_le (show (pre.map Op.words).length≤pre.length by simp)] using atX
  have fits:pre.length≤ops.length:=by rw [←eq];simp
  obtain ⟨st,hst,n,hn,same⟩:=reachedJob R η [k,s] (ops.map Op.words) pre.length (by simpa using fits) x endX
  exact same ▸ cost pre.length fits _ hst n hn
private theorem stationary {w} (R:Program) (η:ℕ→BitVec w) (x:Config w) (h:IsCompleted R x) (a:ℕ) : run R η x a=x:=by
  induction a with
  | zero=>rfl
  | succ a ih=>
    change (step R η)^[a+1] x=x;rw [Function.iterate_succ_apply'];change step R η (run R η x a)=x;rw [ih]
    obtain ⟨⟨j,h⟩,inp⟩:=h;simp [step,h,inp]
private theorem zeroBudget {w} (R:Program) (η:ℕ→BitVec w) (k s:ℕ) (ops:List Op) (n:ℕ) (S:ℝ) (cost:SourceJobCells R η k s ops S) :
    LeReal (usedCells (run R η (initConfig w [k,s]) n)) S:=by
  classical
  let st:=initConfig w [k,s]
  by_cases lo:(n:ℕ∞)≤time R η st
  · exact cost 0 (Nat.zero_le _) st rfl n lo
  · have existsN:∃j,IsCompleted R (run R η st j):=by
      by_contra! nope;simp [time,nope] at lo
    let j:=Nat.find existsN
    have read:IsCompleted R (run R η st j):=Nat.find_spec existsN
    have jl:(j:ℕ∞)≤time R η st:=by unfold time;refine le_iInf fun n=>le_iInf fun done=>?_;exact_mod_cast Nat.find_min' existsN done
    have jn:j≤n:=by by_contra! gt;apply lo;exact (show (n:ℕ∞)≤j by exact_mod_cast gt.le).trans jl
    have same:run R η st n=run R η st j:=by
      change (step R η)^[n] st=_
      rw [show n=(n-j)+j by omega,Function.iterate_add_apply]
      exact stationary R η _ read _
    exact same ▸ cost 0 (Nat.zero_le _) st rfl j jl

theorem solution (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ)
    (last i:ℕ) (o:Op) (got:σ[i]?=some o) {w:ℕ} (ω v:ℕ→BitVec w) (prev:BankConfig w) (S T:ℝ) :
    let op:=i+1;let L:=program R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let s:=prefixSize k σ A.start;let t:=prefixSize k σ B.start;let p:=onlineReplay k cap σ i
    let f:=bankFeed prev o.words;let a:=p.1.roles.live;let b:=p.1.roles.background;let r:=p.1.roles.retired
    LaneBoundary R cap slice k σ last i v prev → bankStart L ω [k] (σ.map Op.words) op=some f →
    SourceJobCells R (laneWords A.tag v) k s A.history S → SourceJobCells R (laneWords B.tag v) k t B.history T →
    let slots:=3*p.1.queue.edits.length;let old:=(bankKeys f r.val).card;let snap:=(bankKeys f snapshotBank).card
    (bankKeys f a.val).card≤⌊S⌋₊ ∧ (bankKeys f b.val).card≤⌊T⌋₊ ∧
    otherBankCells f a.val≤⌊T⌋₊+old+snap+slots ∧ otherBankCells f b.val≤⌊S⌋₊+old+snap+slots ∧
    otherBankCells f snapshotBank≤⌊S⌋₊+⌊T⌋₊+old+slots := by
  intro op L A B s t p f a b r boundary start ca cb slots old snap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨head,queue⟩,⟨x,src,_,lx⟩,back⟩:=boundary
  have control:=online_fifo_controller k cap σ (flush k hk σ valid) i (List.getElem?_eq_some_iff.mp got).choose.le
  obtain ⟨ab,br,ra⟩:=control.1.distinct
  obtain ⟨live,rest,other⟩:=control.2 o got
  have former:p.2.live<+:A.history:=⟨[o],live⟩
  have bg:p.2.background<+:B.history:=⟨_,by rw [←other,List.append_assoc]⟩
  have ac:(bankKeys f a.val).card≤⌊S⌋₊:=floorOcc f a x S lx.2.1 (budgetPrefix R _ k s A.history p.2.live former x src S ca)
  have bc:(bankKeys f b.val).card≤⌊T⌋₊:=by
    rcases back with ⟨_,_,N,lane,_⟩|⟨_,y,src,_,lane⟩
    · exact floorOcc f b _ T lane.2.1 (zeroBudget R _ k t B.history N T cb)
    · exact floorOcc f b y T lane.2.1 (budgetPrefix R _ k t B.history p.2.background bg y src T cb)
  have bound:= (native_fifo_seven_bank_accounting R cap slice w ω [k] (σ.map Op.words) op f start 0).2.2 p.1.roles ab (Ne.symm ra) br head _ queue.2.2.2.2
  change f.cells.support.card≤(bankKeys f a.val).card+(bankKeys f b.val).card+old+snap+3*(p.1.queue.edits.map _).length at bound
  simp only [List.length_map] at bound
  have ha:=splitBank f a.val;have hb:=splitBank f b.val;have hs:=splitBank f snapshotBank
  dsimp only [slots,snap] at *
  exact ⟨ac,bc,by omega,by omega,by omega⟩
