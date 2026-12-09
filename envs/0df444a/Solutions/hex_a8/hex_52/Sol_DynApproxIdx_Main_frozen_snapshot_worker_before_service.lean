-- Prove2me | solution 1 for DynApproxIdx.Main.frozen_snapshot_worker_before_service
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:48:00.414191+00:00
-- url     : https://prove2.me/submissions/006dcf6d-d3ec-46a7-9ad9-a1d2bd8d8241

import Definitions.hex_c4.hex_03.Def_DynApproxIdx_Main_FrozenSnapshotRAM
import Definitions.hex_a3.hex_46.Def_DynApproxIdx_Main_PhaseReplay

open DynBrooks DynApproxIdx.Main

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem nextLe (n : ℕ) (o : Op) : TextScan.nextLength n o ≤ n+1 := by
  cases o <;> simp [TextScan.nextLength]; split <;> omega
private theorem planCount (n : ℕ) (op : Op) {w : ℕ} (h : n < 2^(w-1)) (hOne : 1 < 2^(w-1)) :
    ∀ r∈TextScan.ofOp n op, ScanCountFits w (some r) := by
  cases op with
  | ins p x =>
    simp [TextScan.ofOp,ScanCountFits]; omega
  | del p =>
    have wp : w-1 ≠ 0 := by intro eq; rw [eq,pow_zero] at hOne; omega
    by_cases valid:p < n <;> simp [TextScan.ofOp,valid,ScanCountFits,wp] <;> omega
  | qry kind pat => simp [TextScan.ofOp,ScanCountFits,h]
private theorem plansFit {w : ℕ} (ops : List Op) (n : ℕ) (bound : n+ops.length < 2^(w-1)) (hOne : 1 < 2^(w-1)) :
    ∀ f∈TextScan.editPlans n ops, ∀ x∈f, ScanCountFits w (some x) := by
  induction ops generalizing n with
  | nil => simp [TextScan.editPlans]
  | cons o os ih =>
    intro f hf; simp [TextScan.editPlans] at hf
    rcases hf with rfl | hf
    · exact planCount _ _ (by omega) hOne
    · have hNext:=nextLe n o; simp only [List.length_cons] at bound
      exact ih (TextScan.nextLength n o) (by omega) f hf
private theorem plansLength (ops : List Op) (n : ℕ) : (TextScan.editPlans n ops).length=ops.length := by
  induction ops generalizing n with | nil=>rfl | cons o os ih=>simp [TextScan.editPlans,ih]
private theorem identityEdits (r : ℕ) (T : List ℕ) :
    (List.replicate r (.qry .oneH [] : Op)).foldl (fun t o=>o.apply t) T=T := by
  induction r with | zero=>rfl | succ r ih=>simpa [List.replicate_succ,Op.apply] using ih
private theorem capacity (n : ℕ) : 2^Nat.clog 2 n ≤ 2*max 1 n := by
  by_cases hn : 1 < n
  · have h:=Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
    rw [Nat.pred_eq_sub_one] at h
    have positive:=Nat.clog_pos (by decide : 1 < 2) hn
    calc
      _ = 2^(Nat.clog 2 n-1)*2 := by rw [←pow_succ]; congr 1; omega
      _ ≤ _ := by omega
  · rw [Nat.clog_of_right_le_one (by omega),pow_zero]; omega
private theorem timer (old now jobs ticks : ℕ) (hm : 2 ≤ now) (hd : old ≤ now+phaseLength old)
    (hj : jobs ≤ phaseLength old)
    (bound : ticks ≤ 150*(1+7*2^Nat.clog 2 jobs)*(Nat.clog 2 jobs+1)) :
    ticks+512*(1+old+now+2^Nat.clog 2 jobs) ≤ ((phaseLength now+1)/2)*(100000*(1+Nat.clog 2 now)) := by
  have grow : old ≤ 2*now := by unfold phaseLength at *; omega
  have jn : jobs ≤ now := by unfold phaseLength at *; omega
  have m : 2^Nat.clog 2 jobs ≤ 2*now := (capacity jobs).trans (by omega)
  have lh:=Nat.clog_mono_right 2 jn
  have prep : ticks ≤ 150*(1+14*now)*(Nat.clog 2 now+1) :=
    bound.trans (Nat.mul_le_mul (by omega) (by omega))
  let r:=(phaseLength now+1)/2
  have per : now ≤ 16*r := by dsimp [r]; unfold phaseLength; omega
  have rp : 1 ≤ r:=by omega
  have h1 : 150*(1+14*now) ≤ 33750*r:=by omega
  have h2 : 512*(1+old+now+2^Nat.clog 2 jobs) ≤ 42000*r:=by omega
  calc
    _ ≤ (33750*r)*(Nat.clog 2 now+1)+42000*r := by
      exact Nat.add_le_add (prep.trans (Nat.mul_le_mul_right _ h1)) h2
    _ ≤ (33750*r)*(Nat.clog 2 now+1)+(42000*r)*(Nat.clog 2 now+1) := by
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega : 0 < Nat.clog 2 now+1)) _
    _ ≤ r*(100000*(1+Nat.clog 2 now)) := by nlinarith

private theorem planDeadline (tree : SnapshotTreeLevelsSpec)
    (sem : ∀ (T : List ℕ) (ops : List Op),
      TextScan.materialize T ops=ops.foldl (fun t o=>o.apply t) T ∧
      ∀ f∈TextScan.levels (Nat.clog 2 ops.length) (TextScan.editPlans T.length ops), TextScan.consumed f ≤ T.length)
    (old now : ℕ) (T : List ℕ) (edits : List Op)
    (hm : 2 ≤ now) (drift : old ≤ now+phaseLength old)
    (_base : T.length ≤ old) (arrivals : edits.length ≤ phaseLength old) :
    let h:=Nat.clog 2 edits.length
    let m:=2^h
    let full:=edits++List.replicate (m-edits.length) (.qry .oneH [])
    let plans:=TextScan.editPlans T.length full
    m ≤ 2*now ∧ plans.length=m ∧
    ∀ (P : Program) (e done : ℕ), (∀ i < (scanTreeLevels e done).length, P[e+i]?=(scanTreeLevels e done)[i]?) →
    ∀ (w : ℕ) (η : ℕ→BitVec w) (c : Config w) (a b : ℕ),
      c.pc=e → c.mem 20=BitVec.ofNat w 7 → c.mem 21=BitVec.ofNat w (7*m) →
      c.mem 22=BitVec.ofNat w a → c.mem 23=BitVec.ofNat w b →
      25 ≤ a → 25 ≤ b → a+7*m+4 < 2^(w-1) → b+7*m+4 < 2^(w-1) →
      scanApart a (7*m) b (7*m) → ScanLayer c a 7 plans → ZeroRange c b (7*m) →
      T.length+m < 2^(w-1) →
      ∃ (t : ℕ) (f : List TextScan),
        t+512*(1+old+now+m) ≤ ((phaseLength now+1)/2)*(100000*(1+Nat.clog 2 now)) ∧
        TextScan.run f T=edits.foldl (fun x o=>o.apply x) T ∧ TextScan.consumed f ≤ T.length ∧
        let d:=run P η c t; let src:=if h%2=0 then a else b; let dst:=if h%2=0 then b else a;
        d.pc=done ∧ d.mem 22=BitVec.ofNat w src ∧ d.mem 23=BitVec.ofNat w dst ∧
        ScanSlot d src (7*m) f ∧ ZeroRange d dst (7*m) ∧
        (∀ i≥25, ¬inSpan a (7*m) i → ¬inSpan b (7*m) i → d.mem i=c.mem i) ∧
        ∀ j ≤ t, let z:=run P η c j;
          z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
          usedCells z ≤ usedCells c+(70+21*m : ℕ) := by
  let h:=Nat.clog 2 edits.length
  let m:=2^h
  let full:=edits++List.replicate (m-edits.length) (.qry .oneH [])
  let plans:=TextScan.editPlans T.length full
  have below : edits.length ≤ m := Nat.le_pow_clog (by decide) _
  have fl : full.length=m := by simp [full]; omega
  have pl : plans.length=m := (plansLength full T.length).trans fl
  have scale : edits.length ≤ now := by unfold phaseLength at *; omega
  have room : m ≤ 2*now := (capacity edits.length).trans (by omega)
  refine ⟨room,pl,?_⟩
  intro P e done linked w η c a b hp r20 r21 r22 r23 la lb aw bw apart src clean signed
  have fits:=plansFit (w:=w) full T.length (by rwa [fl]) (by omega)
  obtain ⟨t,tlim,pc,rs,rd,single,data,erase,frame,trace⟩:=tree P e done linked w η c a b h plans hp r20 r21
    r22 r23 la lb aw bw apart pl src clean fits
  obtain ⟨f,only⟩ : ∃ f, TextScan.levels h plans=[f] := List.length_eq_one_iff.mp single
  obtain ⟨answer,safe⟩:=sem T full
  have log : Nat.clog 2 full.length=h := by rw [fl]; exact Nat.clog_pow 2 h (by decide)
  have eq : TextScan.run f T=edits.foldl (fun t o=>o.apply t) T := by
    unfold TextScan.materialize at answer
    rw [log] at answer
    change (match TextScan.levels h plans with | []=>T | u::_=>TextScan.run u T)=_ at answer
    rw [only] at answer
    exact answer.trans (by simp [full,List.foldl_append,identityEdits])
  have consumed := safe f (by rw [log]; change f∈TextScan.levels h plans; simp [only])
  have fc : ScanSlot (run P η c t) (if h%2=0 then a else b) (7*m) f := by
    have hh:=data 0 f (by rw [only]; rfl)
    simpa using hh
  refine ⟨t,f,timer old now edits.length t hm drift arrivals tlim,eq,consumed,pc,rs,rd,fc,erase,frame,?_⟩
  intro j hj
  simpa only [h,←Nat.mul_assoc] using trace j hj

private theorem splitPair {A B : Type} (p : A×B) : ∃ a b, p=(a,b) := ⟨p.1,p.2,rfl⟩
private theorem literalRun : ∀ (T : List ℕ) (g : List TextScan),
    (TextScan.countedMerge (T.map TextScan.emit) g).2=(TextScan.run g T).map TextScan.emit
  | T,[] => by rw [TextScan.countedMerge,TextScan.run]; rfl
  | T,.emit x::gs => by
    have ih:=literalRun T gs
    obtain ⟨t,out,he⟩:=splitPair (TextScan.countedMerge (T.map TextScan.emit) gs)
    rw [he] at ih
    rw [TextScan.countedMerge,he]; simpa [TextScan.run] using ih
  | [],.use b m::gs => by
    have ih:=literalRun [] gs
    obtain ⟨t,out,he⟩:=splitPair (TextScan.countedMerge [] gs)
    change (TextScan.countedMerge [] gs).2=_ at ih; rw [he] at ih
    cases b <;> simp [TextScan.countedMerge,he,TextScan.run,ih]
  | x::xs,.use b 0::gs => by
    have ih:=literalRun (x::xs) gs
    obtain ⟨t,out,he⟩:=splitPair (TextScan.countedMerge (.emit x::xs.map TextScan.emit) gs)
    change (TextScan.countedMerge (.emit x::xs.map TextScan.emit) gs).2=_ at ih; rw [he] at ih
    cases b <;> simp [TextScan.countedMerge,he,TextScan.run,ih]
  | x::xs,.use b (m+1)::gs => by
    have ih:=literalRun xs (.use b m::gs)
    obtain ⟨t,out,he⟩:=splitPair (TextScan.countedMerge (xs.map TextScan.emit) (.use b m::gs))
    rw [he] at ih
    cases b <;> simp [TextScan.countedMerge,he,TextScan.run] at * <;> simp [ih]
termination_by T g => T.length+g.length
decreasing_by all_goals simp_wf
private theorem recordFits {w : ℕ} (f : List TextScan) : TextScan.consumed f < 2^(w-1) →
    ∀ x∈f, ScanCountFits w (some x) := by
  induction f with
  | nil => simp
  | cons head fs ih =>
    intro h x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · cases x <;> simp [TextScan.consumed,ScanCountFits] at * <;> omega
    · apply ih _ x hx; cases head <;> simp [TextScan.consumed] at h <;> omega

private def put {w : ℕ} (c : Config w) (loc i : ℕ) (v : BitVec w) : Config w :=
  {c.assign i v with pc:=loc}
private def go {w : ℕ} (c : Config w) (loc : ℕ) : Config w := {c with pc:=loc}
@[simp] private theorem readPut {w : ℕ} (c : Config w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).mem a = if a=i then v else c.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]
@[simp] private theorem readGo {w : ℕ} (c : Config w) (loc a : ℕ) : (go c loc).mem a=c.mem a := rfl
private theorem next {w t : ℕ} {P : Program} {η : ℕ → BitVec w} {c x y : Config w}
    (h : run P η c t=x) (g : step P η x=y) : run P η c (t+1)=y := by
  change (step P η)^[t+1] c=_
  rw [Function.iterate_succ_apply']; change step P η (run P η c t)=y; rw [h]; exact g
private theorem addAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.add i j k)) (v : BitVec w) (hv : c.mem j+c.mem k=v) :
    step P η c = put c (ep+1) i v := by simp [step,hp,h,put,Config.assign,hv]
private theorem subAt {w i j k ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.sub i j k)) (v : BitVec w) (hv : c.mem j-c.mem k=v) :
    step P η c = put c (ep+1) i v := by simp [step,hp,h,put,Config.assign,hv]
private theorem oneAt {w i ep : ℕ} {P : Program} {η : ℕ → BitVec w} {c : Config w}
    (hp : c.pc=ep) (h : P[ep]?=some (.one i)) : step P η c=put c (ep+1) i 1 := by
  simp [step,hp,h,put,Config.assign]
private def Links (P : Program) (e : ℕ) (Q : Program) := ∀ j < Q.length, P[e+j]?=Q[j]?
private theorem middle {P x y z : Program} {e : ℕ} (h : Links P e (x++y++z)) :
    Links P (e+x.length) y := by
  intro i hi
  have hh:=h (x.length+i) (by simp only [List.length_append]; omega)
  rw [List.getElem?_append_left (show x.length+i < (x++y).length by simp; omega),
    List.getElem?_append_right (by omega)] at hh
  simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using hh

private theorem eqMemSpace {w : ℕ} {c d : Config w} (h : c.mem=d.mem) : usedCells c=usedCells d := by
  simp only [usedCells,h]
private theorem addSpace {w : ℕ} {c d : Config w} (fin : Finset ℕ)
    (h : ∀ i∉fin, d.mem i=c.mem i) : usedCells d ≤ usedCells c+(fin.card:ℕ) := by
  have sub : {i:ℕ | d.mem i ≠ 0}⊆ {i:ℕ | c.mem i ≠ 0} ∪ (fin:Set ℕ) := by
    intro i hi
    by_cases h1 : i∈fin
    · exact Or.inr h1
    · left; change c.mem i ≠ 0; change d.mem i ≠ 0 at hi; rwa [h i h1] at hi
  calc
    _ ≤ ({i:ℕ | c.mem i ≠ 0} ∪ (fin:Set ℕ)).encard := Set.encard_mono sub
    _ ≤ _ := by simpa only [usedCells,Set.encard_coe_eq_coe_finsetCard] using
        Set.encard_union_le {i:ℕ | c.mem i ≠ 0} (fin:Set ℕ)
private theorem updatedSpace {w : ℕ} {c d : Config w} {i : ℕ} (h : ∀ a ≠ i, d.mem a=c.mem a) :
    usedCells d ≤ usedCells c+1 := by
  simpa using addSpace {i} (fun a ha => h a (by simpa using ha))
private theorem stepSpace {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) :
    usedCells (step P η c) ≤ usedCells c+1 := by
  have unchanged {d : Config w} (h : d.mem=c.mem) : usedCells d ≤ usedCells c+1 := by
    rw [eqMemSpace h]; exact le_self_add
  cases h:P[c.pc]? with
  | none => exact unchanged (by simp [step,h])
  | some op =>
    cases op with
    | halt => exact unchanged (by simp [step,h])
    | bltz j label => apply unchanged; simp [step,h]; split <;> rfl
    | jmp label => exact unchanged (by simp [step,h])
    | write j => exact unchanged (by simp [step,h])
    | read j =>
      cases hx:c.input with
      | nil => exact unchanged (by simp [step,h,hx])
      | cons x xs =>
        apply updatedSpace (i:=j)
        intro i hi; simp [step,h,hx,Config.assign,Function.update,hi]
    | store i j =>
      apply updatedSpace (i:=(c.mem i).toNat)
      intro a ha; simp [step,h,Config.assign,Function.update,ha]
    | one i | coin i | load i _ | add i _ _ | sub i _ _ | mul i _ _ | udiv i _ _ | umod i _ _ | band i _ _ | bor i _ _ | bxor i _ _ | shl i _ _ | shr i _ _ =>
      apply updatedSpace (i:=i)
      intro a ha
      simp [step,h,Config.assign,Function.update,ha]
private theorem runAdd {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (r t : ℕ) :
    run P η c (r+t)=run P η (run P η c r) t := by
  rw [Nat.add_comm r t,run,Function.iterate_add_apply]; rfl
private theorem runSpace {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (n : ℕ) :
    usedCells (run P η c n) ≤ usedCells c+(n:ℕ) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [runAdd]
    exact (stepSpace P η (run P η c n)).trans (by push_cast; simp only [←add_assoc]; gcongr)
private theorem noWords {w : ℕ} (c : Config w) (a : ℕ) : WordArray c a [] := by intro i hi; simp at hi
private theorem emptySlot {w a s : ℕ} {c : Config w} (hs : 1 ≤ s)
    (h : ∀i < s, c.mem (a+i)=0) : ScanSlot c a s [] := by
  exact ⟨by simpa using hs,by simpa using h 0 (by omega),noWords _ _,fun i _ hi=>h i hi⟩
private theorem emptyIsZero {w a s : ℕ} {c : Config w} (h : ScanSlot c a s []) :
    ∀ i < s, c.mem (a+i)=0 := by
  intro i hi
  cases i with
  | zero => simpa using h.count
  | succ i => exact h.slack _ (by simp) hi
private theorem apartNo {a n b m i : ℕ} (h : scanApart a n b m) (ha : inSpan a n i) :
    ¬inSpan b m i := by unfold scanApart inSpan at *; omega
private theorem apartFlip {a n b m : ℕ} (h : scanApart a n b m) : scanApart b m a n := h.symm
private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega


private theorem slotCongr {w a s : ℕ} {c d : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ScanSlot d a s f := by
  have fit:=h.fits
  refine ⟨fit,(mem _ (by unfold inSpan; omega)).trans h.count,?_,?_⟩
  · intro j hj; have l:=hj; rw [wordsLength] at l
    exact (mem _ (by unfold inSpan; omega)).trans (h.data _ hj)
  · intro j hj hjs; exact (mem _ (by unfold inSpan; omega)).trans (h.slack _ hj hjs)
private theorem zeroCongr {w a s : ℕ} {c d : Config w} (h : ZeroRange c a s)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ZeroRange d a s := by
  intro i hi
  exact (mem _ (by unfold inSpan; omega)).trans (h i hi)

private theorem spend {x y z : ℕ∞} {i j b : ℕ} (h : x ≤ y+(i:ℕ)) (k : y ≤ z+(j:ℕ)) (hb : j+i ≤ b) :
    x ≤ z+(b:ℕ) := calc
  _ ≤ y+(i:ℕ) := h
  _ ≤ (z+(j:ℕ))+(i:ℕ) := by gcongr
  _ ≤ z+(b:ℕ) := by rw [add_assoc,←Nat.cast_add]; gcongr

private def Quiet {w : ℕ} (c d : Config w) := d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos
private theorem bridge {w e done old root out : ℕ} {P : Program} (h : Links P e (frozenSnapshotRAM e done))
    (η : ℕ→BitVec w) (c : Config w) (hp : c.pc=e+140) (hr : c.mem 22=BitVec.ofNat w root)
    (ha : c.mem 25=BitVec.ofNat w old) (hb : c.mem 26=BitVec.ofNat w out) :
    let d:=run P η c 5;
    d.pc=e+145 ∧ d.mem 16=BitVec.ofNat w old ∧ d.mem 17=BitVec.ofNat w root ∧ d.mem 18=BitVec.ofNat w out ∧
    (∀ i≥25, d.mem i=c.mem i) ∧ ∀ j ≤ 5, Quiet c (run P η c j) := by
  have localCode : Links P (e+140) [.one 1,.sub 0 1 1,.add 16 25 0,.add 17 22 0,.add 18 26 0] :=
    middle (x:=scanTreeLevels e (e+140)) h
  let x1:=put c (e+141) 1 (1)
  have p1 : P[e+140]?=some (.one 1):=localCode 0 (by change 0 < 5; decide)
  have h1 : run P η c 1=x1 := next (show run P η c 0=c by rfl) (oneAt hp p1)
  let x2:=put x1 (e+142) 0 (0)
  have p2 : P[e+141]?=some (.sub 0 1 1):=localCode 1 (by change 1 < 5; decide)
  have h2 : run P η c 2=x2 := next h1 (subAt rfl p2 _ (by simp [x1,hr,ha,hb]))
  let x3:=put x2 (e+143) 16 (BitVec.ofNat w old)
  have p3 : P[e+142]?=some (.add 16 25 0):=localCode 2 (by change 2 < 5; decide)
  have h3 : run P η c 3=x3 := next h2 (addAt rfl p3 _ (by simp [x2,x1,hr,ha,hb]))
  let x4:=put x3 (e+144) 17 (BitVec.ofNat w root)
  have p4 : P[e+143]?=some (.add 17 22 0):=localCode 3 (by change 3 < 5; decide)
  have h4 : run P η c 4=x4 := next h3 (addAt rfl p4 _ (by simp [x3,x2,x1,hr,ha,hb]))
  let x5:=put x4 (e+145) 18 (BitVec.ofNat w out)
  have p5 : P[e+144]?=some (.add 18 26 0):=localCode 4 (by change 4 < 5; decide)
  have h5 : run P η c 5=x5 := next h4 (addAt rfl p5 _ (by simp [x4,x3,x2,x1,hr,ha,hb]))

  dsimp only; rw [h5]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [x5,x4,x3]
  · simp [x5,x4]
  · simp [x5]
  · intro j hj; simp [x5,x4,x3,x2,x1,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 16 by omega,show j ≠ 17 by omega,show j ≠ 18 by omega]
  · intro j hj; interval_cases j
    · exact ⟨rfl,rfl,rfl⟩
    · rw [h1]; exact ⟨rfl,rfl,rfl⟩
    · rw [h2]; exact ⟨rfl,rfl,rfl⟩
    · rw [h3]; exact ⟨rfl,rfl,rfl⟩
    · rw [h4]; exact ⟨rfl,rfl,rfl⟩
    · rw [h5]; exact ⟨rfl,rfl,rfl⟩

private theorem prefixLink {P x y : Program} {e : ℕ} (h : Links P e (x++y)) : Links P e x := by
  intro i hi
  exact (h i (by simp; omega)).trans (List.getElem?_append_left hi)
private theorem suffixLink {P x y : Program} {e : ℕ} (h : Links P e (x++y)) : Links P (e+x.length) y := by
  intro i hi
  have hh:=h (x.length+i) (by simp; omega)
  rw [List.getElem?_append_right (by omega)] at hh
  simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using hh
private theorem extendSlot {w a n s : ℕ} {c : Config w} {f : List TextScan} (h : ScanSlot c a n f)
    (bound : n ≤ s) (slack : ZeroRange c (a+n) (s-n)) : ScanSlot c a s f := by
  refine ⟨h.fits.trans bound,h.count,h.data,?_⟩
  intro i lo hi
  by_cases inside:i < n
  · exact h.slack _ lo inside
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show n ≤ i by omega)
    simpa only [Nat.add_assoc] using slack j (by omega)
private theorem extendZero {w a n s : ℕ} {c : Config w} (h : ZeroRange c a n) (bound : n ≤ s)
    (slack : ZeroRange c (a+n) (s-n)) : ZeroRange c a s := by
  intro i hi
  by_cases inside:i < n
  · exact h _ inside
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show n ≤ i by omega)
    simpa only [Nat.add_assoc] using slack j (by omega)
private theorem tailZero {w a n s : ℕ} {c : Config w} (h : ZeroRange c a s) (bound:n ≤ s) :
    ZeroRange c (a+n) (s-n) := by
  intro j hj; simpa only [Nat.add_assoc] using h (n+j) (by omega)
private theorem subSpan {a k n i : ℕ} (sub : inSpan a k i) (h : k ≤ n) : inSpan a n i := by
  unfold inSpan at *; omega
private theorem quietJoin {w : ℕ} {c d z : Config w} (h : Quiet c d) (q : Quiet d z) : Quiet c z :=
  ⟨q.1.trans h.1,q.2.1.trans h.2.1,q.2.2.trans h.2.2⟩

theorem solution (hierarchy : SnapshotTreeLevelsSpec) (merge : SnapshotTreePairSpec)
    (sem : ∀ (T : List ℕ) (ops : List Op),
      TextScan.materialize T ops=ops.foldl (fun t o=>o.apply t) T ∧
      ∀ f∈TextScan.levels (Nat.clog 2 ops.length) (TextScan.editPlans T.length ops), TextScan.consumed f ≤ T.length) :
    FrozenSnapshotSpec := by
  intro old now T edits hm drift base arrivals h m width full plans P e done linked w η c a b previous result size hp r20 r21 ra rb rprev rdest la lb lp lr
    wide oldFits aw bw pw rwrd ab pa pb ar br pr source tailA emptyB oldText emptyResult
  have subTree : Links P e (scanTreeLevels e (e+140)):=prefixLink (prefixLink linked)
  have subPair : Links P (e+145) (scanTreePair (e+145) done) :=
    suffixLink (P:=P) (e:=e) (x:=scanTreeLevels e (e+140)++([.one 1,.sub 0 1 1,.add 16 25 0,.add 17 22 0,.add 18 26 0] : Program)) (y:=scanTreePair (e+145) done) linked
  have avail:width ≤ size:=wide
  have cRange:T.length+m < 2^(w-1) := by dsimp [width] at avail; omega
  obtain ⟨_,_,spec⟩:=planDeadline hierarchy sem old now T edits hm drift base arrivals
  obtain ⟨t,f,timer,correct,safe,pPC,pRoot,pSpare,slot,spareBlank,frame,trace⟩:=spec P e (e+140) subTree w η c a b
    hp r20 r21 ra rb (by omega) (by omega) (by change a+width+4 < 2^(w-1); omega) (by change b+width+4 < 2^(w-1); omega) (by change scanApart a width b width; unfold scanApart at ab ⊢; omega) source
    (fun i hi=>emptyB i (by change i < width at hi; omega)) cRange
  let p:=run P η c t
  let root:=if h%2=0 then a else b
  let spare:=if h%2=0 then b else a
  have choices : root=a ∧ spare=b ∨ root=b ∧ spare=a := by
    by_cases even:h%2=0 <;> simp [root,spare,even]
  have rs : scanApart root size spare size := choices.elim (fun q=>q.1▸q.2▸ab)
    (fun q=>q.1▸q.2▸apartFlip ab)
  have properties : 27 ≤ root ∧ 27 ≤ spare ∧ root+size+4 < 2^(w-1) ∧ scanApart previous size root size ∧
      scanApart previous size spare size ∧ scanApart root size result (2*size) ∧ scanApart spare size result (2*size) := by
    rcases choices with ⟨x,y⟩ | ⟨x,y⟩ <;> rw [x,y] <;> tauto
  obtain ⟨loR,loS,wr,prevRoot,prevSpare,rootDst,spareDst⟩:=properties
  change ∀ i≥25, ¬inSpan a width i → ¬inSpan b width i → p.mem i=c.mem i at frame
  have rootFrame (i : ℕ) (lo : 25 ≤ i) (avoidRoot : ¬inSpan root width i) (avoidSpare : ¬inSpan spare width i) :
      p.mem i=c.mem i := by
    rcases choices with ⟨r,s⟩ | ⟨r,s⟩
    · rw [r] at avoidRoot; rw [s] at avoidSpare; exact frame i lo avoidRoot avoidSpare
    · rw [r] at avoidRoot; rw [s] at avoidSpare; exact frame i lo avoidSpare avoidRoot
  have tails : ZeroRange c (root+width) (size-width) ∧ ZeroRange c (spare+width) (size-width) := by
    have oldB:=tailZero emptyB avail
    rcases choices with ⟨r,s⟩ | ⟨r,s⟩ <;> rw [r,s] <;> exact ⟨by assumption,by assumption⟩
  have afterTail {u v : ℕ} (lo:27 ≤ u) (au: scanApart u size v size) (either : u=root ∧ v=spare ∨ u=spare ∧ v=root)
      (z : ZeroRange c (u+width) (size-width)) : ZeroRange p (u+width) (size-width) := by
    apply zeroCongr z; intro i hi
    have fullU : inSpan u size i := by unfold inSpan at *; omega
    have nV : ¬inSpan v width i := fun hh=>apartNo au fullU (subSpan hh avail)
    have nU : ¬inSpan u width i := by unfold inSpan at *; omega
    have hi0 : 25 ≤ i:=by unfold inSpan at hi; omega
    rcases either with ⟨r,s⟩ | ⟨r,s⟩
    · rw [r] at nU; rw [s] at nV; exact rootFrame i hi0 nU nV
    · rw [r] at nU; rw [s] at nV; exact rootFrame i hi0 nV nU
  have liveInput:=extendSlot (show ScanSlot p root width f from slot) avail
    (afterTail loR rs (Or.inl ⟨rfl,rfl⟩) tails.1)
  have freeSpace:=extendZero (show ZeroRange p spare width from spareBlank) avail
    (afterTail loS (apartFlip rs) (Or.inr ⟨rfl,rfl⟩) tails.2)
  have other {u n : ℕ} (lo:27 ≤ u) (noR : scanApart u n root size) (noS : scanApart u n spare size) :
      ∀ i, inSpan u n i → p.mem i=c.mem i :=
    fun i hi=>rootFrame i (by unfold inSpan at hi; omega) (fun hh=>apartNo noR hi (subSpan hh avail))
      (fun hh=>apartNo noS hi (subSpan hh avail))
  have pOld:=slotCongr oldText (other lp prevRoot prevSpare)
  have pDest:=zeroCongr emptyResult (other lr (apartFlip rootDst) (apartFlip spareDst))
  have reg (j : ℕ) (lo:25 ≤ j) (hi:j < 27) : p.mem j=c.mem j :=
    rootFrame _ lo (by unfold inSpan; omega) (by unfold inSpan; omega)
  let d:=run P η p 5
  obtain ⟨dPC,r16,r17,r18,bridgeFrame,bridgeIO⟩:=bridge linked η p pPC pRoot
    ((reg 25 (by decide) (by decide)).trans rprev) ((reg 26 (by decide) (by decide)).trans rdest)
  have plain {u n : ℕ} (lo:27 ≤ u) : ∀ i, inSpan u n i → d.mem i=p.mem i :=
    fun i hi=>bridgeFrame i (by unfold inSpan at hi; omega)
  have cs : TextScan.consumed f < 2^(w-1) := by omega
  obtain ⟨u,ut,upc,_,_,oldEmpty,rootEmpty,merged,flat,utrace⟩:=merge P (e+145) done subPair w η d
    previous root result size (T.map TextScan.emit) f dPC r16 r17 r18 (by omega) (by omega) (by omega)
    pw wr rwrd prevRoot pr rootDst (slotCongr pOld (plain lp)) (slotCongr liveInput (plain loR))
    (emptySlot (by omega) (zeroCongr pDest (plain lr))) (by
      intro i hi; rcases List.mem_append.mp hi with l | r
      · obtain ⟨x,_,rfl⟩:=List.mem_map.mp l; trivial
      · exact recordFits f cs _ r)
  let z:=run P η d u
  have literal : TextScan.merge (T.map TextScan.emit) f=(edits.foldl (fun x o=>o.apply x) T).map TextScan.emit :=
    (literalRun T f).trans (congrArg (List.map TextScan.emit) correct)
  have spareEnd : ZeroRange z spare size := by
    apply zeroCongr (zeroCongr freeSpace (plain loS))
    intro i hi
    exact flat i (by unfold inSpan at hi; omega) (apartNo (apartFlip prevSpare) hi) (apartNo (apartFlip rs) hi) (apartNo spareDst hi)
  have workEmpty : ZeroRange z a size ∧ ZeroRange z b size := by
    have sr : ZeroRange z root size := emptyIsZero rootEmpty
    rcases choices with ⟨r,s⟩ | ⟨r,s⟩ <;> rw [r] at sr <;> rw [s] at spareEnd <;> tauto
  have reached : run P η c (t+5+u)=z := by rw [runAdd,runAdd P η c t]
  have fsize:=slot.fits
  change 1+2*f.length ≤ 7*m at fsize
  simp only [List.length_map] at ut
  change t+512*(1+old+now+m) ≤ _ at timer
  refine ⟨t+5+u,by omega,?_⟩
  dsimp only; rw [reached]
  refine ⟨upc,literal▸merged,emptyIsZero oldEmpty,workEmpty.1,workEmpty.2,?_,?_⟩
  · intro j lo noP noA noB noD
    have rootNo : ¬inSpan root size j := by rcases choices with ⟨r,_⟩|⟨r,_⟩ <;> rw [r] <;> assumption
    exact (flat j (by omega) noP rootNo noD).trans ((bridgeFrame _ (by omega)).trans
      (frame _ (by omega) (fun hh=>noA (subSpan hh avail)) (fun hh=>noB (subSpan hh avail))))
  have pTrail:=trace t (le_refl _)
  have pSpace : usedCells p ≤ usedCells c+(70+21*m:ℕ):=pTrail.2.2.2
  have dSpace : usedCells d ≤ usedCells c+(75+21*m:ℕ):=spend (runSpace P η p 5) pSpace (by omega)
  have pio : Quiet c p:=⟨pTrail.1,pTrail.2.1,pTrail.2.2.1⟩
  have dio : Quiet c d:=quietJoin pio (bridgeIO 5 (le_refl _))
  intro j hj
  by_cases early:j ≤ t
  · obtain ⟨i0,o0,c0,peak⟩:=trace j early
    exact ⟨i0,o0,c0,spend peak (show usedCells c ≤ usedCells c+(0:ℕ) by simp) (by change 0+(70+21*m) ≤ 110+35*m+2*T.length; omega)⟩
  by_cases middle:j ≤ t+5
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show t ≤ j by omega)
    rw [runAdd]; have io:=quietJoin pio (bridgeIO k (by omega))
    exact ⟨io.1,io.2.1,io.2.2,spend (runSpace P η p k) pSpace (by omega)⟩
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show t+5 ≤ j by omega)
    rw [runAdd,runAdd P η c t]; obtain ⟨i0,o0,c0,peak⟩:=utrace k (by omega)
    have io:=quietJoin dio ⟨i0,o0,c0⟩
    simp only [List.length_map] at peak
    exact ⟨io.1,io.2.1,io.2.2,spend peak dSpace (by omega)⟩
