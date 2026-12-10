-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_serialized_patch_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:20:42.133755+00:00
-- url     : https://prove2.me/submissions/bd530618-7827-48df-8618-ad3800c6152f

import Definitions.hex_cc.hex_95.Def_DynApproxIdx_Main_NativePatchWindowLoad
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeRunBoundaries NativeInternedParsePass NativeNumericFormation NativeNumericBatch OrderedNameTable NativeFragmentSplit NativePatchWindowLoad
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private def Frozen (s d : NatState) := ∀i,128 ≤ i → d.mem i=s.mem i
private abbrev Assigns := List (ℕ×Expr×ℕ)
private def vals (a : Assigns) (s : NatState) : NatState := a.foldl (fun u x=>u.put x.1 x.2.2) s
private def ops (a : Assigns) := NativeFragmentSplit.assigns (a.map (fun x=>(x.1,x.2.1)))
private def Allowed (R : ℕ) (s : NatState) (a : Assigns) := ∀x∈a,(x.1<64) ∧ ∀d:NatState,Frozen s d →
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
private theorem optionKeep {B R top r : ℕ} (a : Table) (s d : NatState)
    (old : optionPlaced B R top s r a) (root:d.mem r=s.mem r) (same : ∀i,128 ≤ i → d.mem i=s.mem i) : optionPlaced B R top d r a := by
  have keep (b : Bin) (p : ℕ) (h:placed B R top s.mem p b) : placed B R top d.mem p b := by
    induction b generalizing p with
    | tip k n =>
      obtain ⟨lo,hi,row,tail⟩:=h
      refine ⟨lo,hi,?_,tail⟩
      intro i
      rw [same _ (by omega),same (p+5) (by omega),same (p+6) (by omega),row i]
    | fork deg a b ha hb =>
      obtain ⟨lo,hi,row,pa,pb⟩:=h
      refine ⟨lo,hi,?_,?_,?_⟩
      · intro i
        rw [same _ (by omega),same (p+5) (by omega),same (p+6) (by omega),row i]
      · rw [same (p+5) (by omega)];exact ha _ pa
      · rw [same (p+6) (by omega)];exact hb _ pb
  cases a with
  | none => exact root.trans old
  | some a => change placed _ _ _ _ (d.mem r) _;rw [root];exact keep _ _ old

private theorem edgeLen (a : Edge) : (one a).length=a.toList.length := by simp [one]

private theorem prep (R B top last U src root : ℕ) (which : Window) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge)
    (xs : List ℕ) (t : Table) (s : NatState) (ok : Input R B top last U src root which w side mode a b xs t s) :
  ∃ d,BEval R (load which) s 7 d ∧ NativePatchEmission.Input R B top src last w side mode a b xs t d ∧
    d.input=s.input ∧ d.output=s.output ∧ ∀i,i∉changed → d.mem i=s.mem i := by
  let n:=(narrow a b xs).length
  let A:Assigns:=[(1,loadWord (header+10),B),(6,loadWord (header+8),top),(50,loadWord (header+9),root),
    (58,loadWord (startField which),src),(57,loadWord (startField which+1),src+3*n),(59,loadWord (limitField which),last),(60,loadWord (limitField which),last)]
  let d:=vals A s
  obtain ⟨bFit,radix,big⟩:=ok.radix
  have lo:=ok.topLo
  obtain ⟨heap,sourceFit,lastFit⟩:=ok.capacity
  obtain ⟨argB,argT,argR,argL⟩:=ok.control
  change src+9*n ≤ last at sourceFit
  have rootFit : root < R := by
    have tree:=ok.tree
    cases t with
    | none =>
      change (s.put 50 root).mem 50=0 at tree
      simp [NatState.put] at tree
      omega
    | some a =>
      have lo : (s.put 50 root).mem 50+13 ≤ top := by cases a <;> exact tree.2.1
      simp [NatState.put] at lo
      omega
  have len : n=a.toList.length+xs.length+b.toList.length := by simp [n,narrow,edgeLen,Nat.add_assoc]
  have al : a.toList.length≤1 := by cases a <;> simp
  have start : s.mem (startField which)=src := ok.window.1.trans ok.source.symm
  have stop : s.mem (startField which+1)=src+3*n := by rw [ok.window.2.1,ok.source,len];have h:=ok.middle;omega
  have memory (i : ℕ) (hi:128 ≤ i) (addr:i<R) (x : ℕ) (hit:s.mem i=x) (fit:x<R) (z : NatState) (same : Frozen s z) : V R z (loadWord i) x := by
    have eq : z.mem i=x := (same i hi).trans hit
    exact ⟨⟨addr,.inr hi,eq.trans_lt fit⟩,eq⟩
  have fieldLo : 151 ≤ startField which := by cases which <;> decide
  have fieldHi : startField which+1 ≤ 154 := by cases which <;> decide
  have limLo : 156 ≤ limitField which := by cases which <;> decide
  have limHi : limitField which ≤ 157 := by cases which <;> decide
  have ctlFit := ok.headerFit
  have hR : Allowed R s A := by
    intro x hx
    simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨by dsimp only;decide,?_⟩;intro z same
    · exact memory (header+10) (by decide) (by change 138<R;omega) B argB radix z same
    · exact memory (header+8) (by decide) (by change 136<R;omega) top argT (by omega) z same
    · exact memory (header+9) (by decide) (by change 137<R;omega) root argR rootFit z same
    · exact memory (startField which) (by omega) (by omega) src start (by omega) z same
    · exact memory (startField which+1) (by omega) (by omega) _ stop (by omega) z same
    · exact memory (limitField which) (by omega) (by omega) last argL lastFit z same
    · exact memory (limitField which) (by omega) (by omega) last argL lastFit z same
  obtain ⟨di,doo,free⟩:=valuesKeep A s
  have effect : BEval R (load which) s 7 d := evalPlan A hR s (fun _ _=>rfl)
  have uniq : (A.map Prod.fst).Nodup := by change ([1,6,50,58,57,59,60]:List ℕ).Nodup;decide
  have value (r : ℕ) (e : Expr) (x : ℕ) (h:(r,e,x)∈A) : d.mem r=x := loaded A s uniq h
  have memD (i : ℕ) (h:i∉changed) : d.mem i=s.mem i := by
    apply free i
    intro x hx eq
    apply h
    have : i∈A.map Prod.fst := List.mem_map.mpr ⟨x,hx,eq⟩
    simp [A] at this
    simp [changed]
    tauto
  have above (i : ℕ) (a:128 ≤ i) : d.mem i=s.mem i := memD i (by simp [changed];omega)
  have r50 : d.mem 50=root := value 50 (loadWord (header+9)) root (by simp [A])
  have t' : optionPlaced B R top d 50 t := optionKeep t _ _ ok.tree (r50.trans (by simp [NatState.put]))
    (fun i h=>(above i h).trans (putEq _ _ _ _ (by omega)).symm)
  have win : wordsAt d.mem src (source w side (narrow a b xs)) := by
    have old := ok.window.2.2
    rw [←ok.source] at old
    exact fun i hi=>(above _ (by have :=ok.source;have :=ok.middle;omega)).trans (old i hi)
  obtain ⟨lf,words,mass,nc⟩:=ok.symbols
  refine ⟨d,effect,⟨⟨bFit,radix,big,lf,words,mass,nc,lo,heap,sourceFit,lastFit,?_,?_,?_,?_,?_,?_,t',win⟩,?_⟩,di,doo,memD⟩
  · exact value 1 (loadWord (header+10)) B (by simp [A])
  · exact value 6 (loadWord (header+8)) top (by simp [A])
  · exact value 58 (loadWord (startField which)) src (by simp [A])
  · exact value 57 (loadWord (startField which+1)) (src+3*n) (by simp [A])
  · exact value 59 (loadWord (limitField which)) last (by simp [A])
  · exact value 60 (loadWord (limitField which)) last (by simp [A])
  · intro hm
    obtain ⟨expand,fill,r62,r63⟩:=ok.runBounds hm
    exact ⟨expand,fill,(memD 62 (by decide)).trans r62,(memD 63 (by decide)).trans r63⟩

theorem solution : NativePatchWindowLoad.Spec := by
  refine ⟨prep,?_,?_,?_⟩
  · intro which
    cases which <;> dsimp [NativePatchWindowLoad.load,NativePatchWindowLoad.fields,assigns,loadWord,Cmd.room,Expr.need,startField,limitField,header,oldSpan,newSpan] <;> decide
  · intro R s addr fit
    exact .store addr (.inr (by change 128 ≤ savedOrigin;decide)) ⟨.inl (by decide),fit⟩
  · dsimp [keepOrigin,Cmd.room,Expr.need];decide
