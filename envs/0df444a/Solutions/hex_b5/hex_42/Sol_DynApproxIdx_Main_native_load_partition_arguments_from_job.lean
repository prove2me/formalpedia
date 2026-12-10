-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_partition_arguments_from_job
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:44:09.371288+00:00
-- url     : https://prove2.me/submissions/a06d1868-7327-4fcc-92b6-d8e0541dbc89

import Definitions.hex_dc.hex_96.Def_DynApproxIdx_Main_NativePartitionArmArguments
open DynApproxIdx.Main RangeTree.RAM SignatureArena NativeOrderedLookup NativeNumericFormation NativeSubstringPassInput NativeFragmentSplit
open NativePartitionArmArguments
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
private def Frozen (s d : NatState) := ∀i,62 ≤ i → d.mem i=s.mem i
private abbrev Assigns := List (ℕ×Expr×ℕ)
private def vals (a : Assigns) (s : NatState) : NatState := a.foldl (fun u x=>u.put x.1 x.2.2) s
private def ops (a : Assigns) := NativeFragmentSplit.assigns (a.map (fun x=>(x.1,x.2.1)))
private def Allowed (R : ℕ) (s : NatState) (a : Assigns) := ∀x∈a,x.1<62 ∧ ∀d:NatState,Frozen s d →
  x.2.1.small R d.mem ∧ x.2.1.eval d.mem=x.2.2
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem evalPlan {R s} (a : Assigns) (ok : Allowed R s a) (d : NatState) (same : Frozen s d) :
    BEval R (ops a) d a.length (vals a d) := by
  induction a generalizing d with
  | nil => exact .skip _
  | cons h t ih =>
    have ⟨tiny,valid⟩:=ok h (by simp)
    have ⟨v,e⟩:=valid d same
    have put : BEval R (.set h.1 h.2.1) d 1 (d.put h.1 h.2.2) := e ▸ Executes.set v
    have tail:=ih (fun x inc=>ok x (List.mem_cons_of_mem _ inc)) (d.put h.1 h.2.2) (fun i hi=>(putEq _ _ _ _ (by omega)).trans (same i hi))
    obtain ⟨r,expr,n⟩:=h
    change BEval _ (.seq (.set r expr) (ops t)) d (t.length+1) (vals t (d.put r n))
    rw [Nat.add_comm t.length 1];exact .seq put tail
private theorem valuesKeep (a : Assigns) (s : NatState) : (vals a s).input=s.input ∧ (vals a s).output=s.output ∧
    ∀i,(∀x∈a,x.1≠i) → (vals a s).mem i=s.mem i := by
  induction a generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih =>
    have ⟨ip,ot,keep⟩:=ih (s.put h.1 h.2.2)
    exact ⟨ip,ot,fun i hi=>(keep _ (fun x hx=>hi _ (List.mem_cons_of_mem _ hx))).trans (putEq _ _ _ _ (hi _ (by simp)).symm)⟩
private theorem loaded (a : Assigns) (s : NatState) (uniq : (a.map Prod.fst).Nodup) {x} (mem : x∈a) : (vals a s).mem x.1=x.2.2 := by
  induction a generalizing s with
  | nil => cases mem
  | cons h t ih =>
    have ⟨absent,uniq'⟩:=List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with rfl|inT
    · have h:= (valuesKeep t (s.put x.1 x.2.2)).2.2 x.1 (fun z hz eq=>absent (List.mem_map.mpr ⟨z,hz,eq⟩))
      exact h.trans (by simp [NatState.put])
    · exact ih (s.put h.1 h.2.2) uniq' inT
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem cellV {R r p : ℕ} (xs : List ℕ) (s d : NatState) (base : s.mem r=p) (big : 128 ≤ p)
    (tiny : r<64) (high : 62≤r) (cap : p+xs.length<R) (words : wordsAt s.mem p xs) (fits : ∀v∈xs,v<R) (keep : Frozen s d)
    (i : ℕ) (ok : i<xs.length) : V R d (cell r i) xs[i]! := by
  have ptr := (keep r high).trans base
  have val := (keep (p+i) (by omega)).trans (words i ok)
  have f : xs[i]!<R := fits _ (by rw [getElem!_pos xs i ok];exact List.getElem_mem ok)
  have read : (cell r i).eval d.mem=xs[i]! := by simpa [cell,pointer,Expr.eval,Op.nat,ptr] using val
  refine ⟨?_,read⟩
  exact ⟨⟨⟨Or.inl tiny,ptr.trans_lt (by omega)⟩,by change i<R;omega⟩,Or.inr (by change 128 ≤ d.mem r+i;omega),read.trans_lt f⟩
private theorem vadd {R x y : ℕ} {a b : Expr} {s : NatState} (v : V R s a x) (t : V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨v.1,t.1⟩,congrArg₂ Nat.add v.2 t.2⟩
private theorem vmul {R x y : ℕ} {a b : Expr} {s : NatState} (v : V R s a x) (t : V R s b y) : V R s (a*b) (x*y) :=
  ⟨⟨v.1,t.1⟩,congrArg₂ Nat.mul v.2 t.2⟩

private theorem esize (x : EndRow) : (EndWords x).length=2 := by cases x <;> rfl
private theorem recordSize (g : Plan) : (jobWords g).length=8 := by simp [jobWords,esize]
private theorem leftRead (g : Plan) : ∀id n,g.leftEnd=some (id,n) → (jobWords g)[4]! = id+1 ∧ (jobWords g)[5]! = n := by
  intro id n hit
  cases h:g.rightEnd <;> simp [jobWords,hit,h,EndWords]
private theorem rightRead (g : Plan) : ∀id n,g.rightEnd=some (id,n) → (jobWords g)[6]! = id+1 ∧ (jobWords g)[7]! = n := by
  intro id n hit
  cases h:g.leftEnd <;> simp [jobWords,hit,h,EndWords]
private theorem leftAbsent (g : Plan) (h:g.leftEnd=none) : (jobWords g)[5]! = 0 := by cases e:g.rightEnd <;> simp [jobWords,h,e,EndWords]
private theorem rightAbsent (g : Plan) (h:g.rightEnd=none) : (jobWords g)[7]! = 0 := by cases e:g.leftEnd <;> simp [jobWords,h,e,EndWords]

private def assignments (g : Plan) : Assigns :=
  [(30,cell 62 0,g.leftBase),(29,cell 62 0+6*cell 62 1,g.leftBase+6*g.leftIds.length),
   (33,cell 62 2,g.rightBase),(32,cell 62 2+6*cell 62 3,g.rightBase+6*g.rightIds.length),
   (52,cell 62 4,(jobWords g)[4]!),(51,cell 62 5,(jobWords g)[5]!),
   (56,cell 62 6,(jobWords g)[6]!),(55,cell 62 7,(jobWords g)[7]!),
   (47,cell 63 0,g.widthBase),(46,cell 63 1,g.sideBase),(35,cell 63 5,g.dst),
   (59,cell 63 1,g.sideBase),(61,cell 63 5,g.dst)]

private theorem leftPacket (g : Plan) {id n : ℕ} (hit:g.leftEnd=some (id,n)) : (id,n)∈g.items := by simp [Plan.items,blocks,hit]
private theorem rightPacket (g : Plan) {id n : ℕ} (hit:g.rightEnd=some (id,n)) : (id,n)∈g.items := by simp [Plan.items,blocks,hit]

theorem solution : NativePartitionArmArguments.Spec := by
  refine ⟨?_,?_⟩
  · intro R inst hdr radix top root last g w s
    dsimp only
    intro good il hl ic hc r62 r63 iw hw iFit hFit positive left right planes
    let a:=assignments g
    let d:=vals a s
    let h:=[g.widthBase,g.sideBase,radix,top,root,g.dst,last]
    have readI (i : ℕ) (hi:i<8) (v : NatState) (eq : Frozen s v) :=
      cellV (jobWords g) s v r62 il (by decide) (by decide) (by simpa [recordSize] using ic) iw iFit eq i (by rwa [recordSize])
    have readH (i : ℕ) (hi:i<7) (v : NatState) (eq : Frozen s v) :=
      cellV h s v r63 hl (by decide) (by decide) hc hw hFit eq i (by simpa [h] using hi)
    have ok : Allowed R s a := by
      intro which member
      simp only [a,assignments,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals refine ⟨by dsimp only;decide,?_⟩;intro u eq
      · exact readI 0 (by decide) u eq
      · exact vadd (readI 0 (by decide) u eq) (vmul (litV u (by change 6<R;omega)) (readI 1 (by decide) u eq))
      · exact readI 2 (by decide) u eq
      · exact vadd (readI 2 (by decide) u eq) (vmul (litV u (by change 6<R;omega)) (readI 3 (by decide) u eq))
      · exact readI 4 (by decide) u eq
      · exact readI 5 (by decide) u eq
      · exact readI 6 (by decide) u eq
      · exact readI 7 (by decide) u eq
      · exact readH 0 (by decide) u eq
      · exact readH 1 (by decide) u eq
      · exact readH 5 (by decide) u eq
      · exact readH 1 (by decide) u eq
      · exact readH 5 (by decide) u eq
    have act : BEval R program s 13 d := evalPlan a ok _ (fun _ _=>rfl)
    have nodup : (a.map Prod.fst).Nodup := by change ([30,29,33,32,52,51,56,55,47,46,35,59,61]:List ℕ).Nodup;decide
    have get (i : ℕ) (e : Expr) (x : ℕ) (hit:(i,e,x)∈a) : d.mem i=x := loaded a s nodup hit
    obtain ⟨di,doo,frame⟩:=valuesKeep a s
    have keep (i : ℕ) (free:i∉changed) : d.mem i=s.mem i :=
      frame i (fun x hx eq=>by
        have h : i∈a.map Prod.fst := List.mem_map.mpr ⟨x,hx,eq⟩
        exact free (show i∈(a.map Prod.fst).toFinset from List.mem_toFinset.mpr h))
    have stable (i : ℕ) (large:128 ≤ i) : d.mem i=s.mem i := keep i (by simp [changed,fields];omega)
    obtain ⟨wl,_,bl,_,leftBase,_,rightBase,_,_,_⟩:=good
    have sameHandles (xs : List ℕ) (p : ℕ) (lower:128 ≤ p) (h:Handles s.mem p xs) : Handles d.mem p xs := by
      induction xs generalizing p with
      | nil=>trivial
      | cons x xs ih=>exact ⟨(stable (p+5) (by omega)).trans h.1,ih _ (by omega) h.2⟩
    have r52:=get 52 (cell 62 4) (jobWords g)[4]! (by simp [a,assignments])
    have r51:=get 51 (cell 62 5) (jobWords g)[5]! (by simp [a,assignments])
    have r56:=get 56 (cell 62 6) (jobWords g)[6]! (by simp [a,assignments])
    have r55:=get 55 (cell 62 7) (jobWords g)[7]! (by simp [a,assignments])
    have leftOK : EndRegs d 52 51 g.leftEnd := by
      cases h:g.leftEnd with
      | none=>exact r51.trans (leftAbsent g h)
      | some x=>obtain ⟨id,n⟩:=x;have p:=leftRead g id n h;exact ⟨r52.trans p.1,r51.trans p.2,positive _ (leftPacket g h)⟩
    have rightOK : EndRegs d 56 55 g.rightEnd := by
      cases h:g.rightEnd with
      | none=>exact r55.trans (rightAbsent g h)
      | some x=>obtain ⟨id,n⟩:=x;have p:=rightRead g id n h;exact ⟨r56.trans p.1,r55.trans p.2,positive _ (rightPacket g h)⟩
    refine ⟨d,act,⟨?_,?_,?_,?_,?_,?_,?_,sameHandles _ _ leftBase left,sameHandles _ _ rightBase right,leftOK,rightOK,?_⟩,?_,?_,di,doo,keep⟩
    · exact get 47 (cell 63 0) _ (by simp [a,assignments])
    · exact get 46 (cell 63 1) _ (by simp [a,assignments])
    · exact get 30 (cell 62 0) _ (by simp [a,assignments])
    · exact get 29 (cell 62 0+6*cell 62 1) _ (by simp [a,assignments])
    · exact get 33 (cell 62 2) _ (by simp [a,assignments])
    · exact get 32 (cell 62 2+6*cell 62 3) _ (by simp [a,assignments])
    · exact get 35 (cell 63 5) _ (by simp [a,assignments])
    · intro b hit;rw [stable _ (by omega),stable _ (by omega)];exact planes b hit
    · exact get 59 (cell 63 1) _ (by simp [a,assignments])
    · exact get 61 (cell 63 5) _ (by simp [a,assignments])
  · dsimp [NativePartitionArmArguments.program,assigns,fields,cell,pointer,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide
