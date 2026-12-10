-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_routing_node
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:38:17.464386+00:00
-- url     : https://prove2.me/submissions/bdb1d3fc-bc1d-421d-8686-04cf90ed176c

import Definitions.hex_2f.hex_80.Def_DynApproxIdx_Main_NativeErrataRoutingNode
import Theorems.hex_69.hex_e7.Thm_DynApproxIdx_Main_native_split_errata_buckets_by_weight
open DynBrooks DynApproxIdx.Main RangeTree.RAM WeightedGroups NativeErrataWeightSplit NativeErrataRoutingNode SignatureArena
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem fetch {R p v : ℕ} (s : NatState) (e : Expr) (ready : e.small R s.mem) (addr : e.eval s.mem=p)
    (lo : 128 ≤ p) (word : s.mem p=v) (vr : v < R) : (Expr.load e).small R s.mem := by
  refine ⟨ready,?_,?_⟩
  · rw [addr];exact Or.inr lo
  · rwa [addr,word]

private def scalar : Expr→Prop
  | .lit _ => True
  | .reg r => r < 64
  | .load _ => False
  | .bin _ a b => scalar a ∧ scalar b
private theorem scalarViews {m n : ℕ→ℕ} (same : ∀j,j < 64 → m j=n j) (e : Expr) (h : scalar e) (R : ℕ) :
    e.eval m=e.eval n ∧ (e.small R m ↔ e.small R n) := by
  induction e with
  | lit v => exact ⟨rfl,Iff.rfl⟩
  | reg r => have eq := same r h; exact ⟨eq,by simp [Expr.small,eq]⟩
  | load a => exact False.elim h
  | bin op a b ia ib =>
    obtain ⟨av,as_⟩:=ia h.1
    obtain ⟨bv,bs⟩:=ib h.2
    exact ⟨by simp [Expr.eval,av,bv],by simp [Expr.small,as_,bs]⟩

private theorem emit (R p r j : ℕ) (es : List Expr) (s : NatState) (rlo : r < 64) (rp : s.mem r=p)
    (lo : 128 ≤ p) (cap : p+j+es.length < R) (args : ∀e∈es,scalar e ∧ e.small R s.mem) :
    ∃ d,BEval R (emitFields r j es) s es.length d ∧ d.input=s.input ∧ d.output=s.output ∧
      NativeNumericFormation.wordsAt d.mem (p+j) (es.map (Expr.eval s.mem)) ∧ ∀i,outside (p+j) es.length i → d.mem i=s.mem i := by
  induction es generalizing j s with
  | nil => exact ⟨s,.skip _,rfl,rfl,by simp [NativeNumericFormation.wordsAt],fun _ _=>rfl⟩
  | cons e es ih =>
    let v:=e.eval s.mem
    let u:=s.put (p+j) v
    have low (i : ℕ) (h : i < 64) : u.mem i=s.mem i := keep _ _ _ _ (by omega)
    have shift (x : Expr) (h : x∈es) := scalarViews low x (args x (by simp [h])).1 R
    have len : p+(j+1)+es.length < R := by simp at cap;omega
    obtain ⟨d,run,di,doo,output,frame⟩:=ih (j+1) u ((low _ rlo).trans rp) len
      (fun x hx=>⟨(args x (by simp [hx])).1,(shift x hx).2.mpr (args x (by simp [hx])).2⟩)
    have evalPtr : (pointer r j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,rp]
    have pFit : (pointer r j).small R s.mem := ⟨atReg s rlo (by omega) rp,by change j < R;omega⟩
    have run0 : BEval R (.store (pointer r j) e) s 1 u := by
      have outside : Outside 64 ((pointer r j).eval s.mem) := by rw [evalPtr];exact Or.inr (by omega)
      have act : BEval R (.store (pointer r j) e) s 1 (s.put ((pointer r j).eval s.mem) v) := .store pFit outside (args _ (by simp)).2
      rwa [evalPtr] at act
    have combined : BEval R (emitFields r j (e::es)) s (1+es.length) d := .seq run0 run
    have vals : es.map (Expr.eval u.mem)=es.map (Expr.eval s.mem) := List.map_congr_left (fun x hx=>(shift x hx).1)
    rw [vals] at output
    refine ⟨d,by simpa [Nat.add_comm] using combined,di,doo,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        have hit : d.mem (p+j)=u.mem (p+j) := frame _ (.inl (by omega))
        simpa [u,NatState.put,v] using hit
      | succ i =>
        have atTail : i < (es.map (Expr.eval s.mem)).length := by simpa using hi
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using output i atTail
    · intro i frame0
      have f : i < p+j ∨ p+j+es.length+1 ≤ i := by simpa [outside,Nat.add_assoc] using frame0
      exact (frame i (f.elim (fun h=>.inl (by omega)) (fun h=>.inr (by omega)))).trans (keep _ _ _ _ (by omega))

private theorem prefixMono (bs : List Item) (i j : ℕ) (le : i ≤ j) (start : ℕ) : prefixWeight start bs i ≤ prefixWeight start bs j := by
  induction bs generalizing i j start with
  | nil => simp [prefixWeight]
  | cons b bs ih =>
    cases i with
    | zero => simp [prefixWeight,mass]
    | succ i =>
      cases j with
      | zero => omega
      | succ j => simpa [prefixWeight,List.take_succ_cons,mass,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih i j (by omega) (start+b.2)

private theorem atBucketSmall {R table : ℕ} {u : NatState} (tableEq : u.mem 3=table) (tableFit : table < R) (three : 3 < R)
    (idx : Expr) (indexFit : idx.small R u.mem) (w : ℕ) (wFit : w < R) : (atBucket idx w).small R u.mem :=
  ⟨⟨atReg u (by decide) tableFit tableEq,⟨three,indexFit⟩⟩,wFit⟩

private theorem prepareNode (R table first last w push : ℕ) (t : Task) (s : NatState)
    (tableLo : 128 ≤ table) (tableFit : table < R) (limit : t.low+t.count < R) (live : 0 < t.count)
    (firstFit : first < R) (lastFit : last+w < R) (cols : input table push t s)
    (fstCol : s.mem (table+3*t.low+1)=first)
    (endCols : s.mem (table+3*(t.low+t.count-1)+1)=last ∧ s.mem (table+3*(t.low+t.count-1)+2)=w) :
    ∃ d,BEval R prepare s 5 d ∧ d.mem 4=first+(last+w-first)/2 ∧ d.mem 60=t.low ∧ d.mem 61=t.count ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉({4,7,8,60,61}:Finset ℕ) → d.mem j=s.mem j := by
  obtain ⟨p3,p10,p11,_,_⟩:=cols
  let a:=s.put 7 first
  let b:=a.put 8 (last+w)
  let c:=b.put 4 (first+(last+w-first)/2)
  let u:=c.put 60 t.low
  let d:=u.put 61 t.count
  have sm0 := atBucketSmall p3 tableFit (by omega) (reg 10) (atReg s (by decide) (by omega) p10) 1 (by omega)
  have eval0 : (atBucket (reg 10) 1).eval s.mem=table+3*t.low+1 := by
    change s.mem 3+3*s.mem 10+1=_;rw [p3,p10]
  have walk0 : BEval R (.set 7 firstBoundary) s 1 a := setVal s
    (fetch s _ sm0 eval0 (by omega) fstCol firstFit) (by change s.mem ((atBucket (reg 10) 1).eval s.mem)=first;rw [eval0,fstCol])
  have ap3 : a.mem 3=table := p3
  have ap10 : a.mem 10=t.low := p10
  have ap11 : a.mem 11=t.count := p11
  have lastSmall : lastBucket.small R a.mem :=
    ⟨⟨atReg a (by decide) (by omega) ap10,atReg a (by decide) (by omega) ap11⟩,by change 1 < R;omega⟩
  have ptr (j : ℕ) : (atBucket lastBucket j).eval a.mem=table+3*(t.low+t.count-1)+j := by
    change a.mem 3+3*(a.mem 10+a.mem 11-1)+j=_;rw [ap3,ap10,ap11]
  have f1 : a.mem (table+3*(t.low+t.count-1)+1)=last := (keep _ _ _ _ (by omega)).trans endCols.1
  have f2 : a.mem (table+3*(t.low+t.count-1)+2)=w := (keep _ _ _ _ (by omega)).trans endCols.2
  have walks1 : BEval R (.set 8 lastBoundary) a 1 b := setVal a
    ⟨fetch a _ (atBucketSmall ap3 tableFit (by omega) _ lastSmall 1 (by omega)) (ptr 1) (by omega) f1 (by omega),
      fetch a _ (atBucketSmall ap3 tableFit (by omega) _ lastSmall 2 (by omega)) (ptr 2) (by omega) f2 (by omega)⟩
    (by change a.mem ((atBucket lastBucket 1).eval a.mem)+a.mem ((atBucket lastBucket 2).eval a.mem)=last+w;rw [ptr,ptr,f1,f2])
  have b7 : b.mem 7=first := by simp [b,a,NatState.put]
  have b8 : b.mem 8=last+w := by simp [b,NatState.put]
  have walks2 : BEval R (.set 4 midpoint) b 1 c := setVal b
    ⟨atReg b (by decide) firstFit b7,⟨⟨atReg b (by decide) lastFit b8,atReg b (by decide) firstFit b7⟩,by change 2 < R;omega⟩⟩
    (by change b.mem 7+(b.mem 8-b.mem 7)/2=_;rw [b7,b8])
  have c10 : c.mem 10=t.low := p10
  have u11 : u.mem 11=t.count := p11
  have walks3 : BEval R (.set 60 (reg 10)) c 1 u := setVal c (atReg c (by decide) (by omega) c10) c10
  have walks4 : BEval R (.set 61 (reg 11)) u 1 d := setVal u (atReg u (by decide) (by omega) u11) u11
  refine ⟨d,.seq walk0 (.seq walks1 (.seq walks2 (.seq walks3 (.seq walks4 (.skip _))))),?_,?_,?_,rfl,rfl,?_⟩
  · simp [d,u,c,NatState.put]
  · simp [d,u,NatState.put]
  · simp [d,NatState.put]
  · intro j h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp [d,u,c,b,a,NatState.put,Function.update_of_ne h.1,Function.update_of_ne h.2.1,Function.update_of_ne h.2.2.1,
      Function.update_of_ne h.2.2.2.1,Function.update_of_ne h.2.2.2.2]

private theorem publishNode (R table push key i : ℕ) (t : Task) (s : NatState)
    (tableLo : 128 ≤ table) (tableFit : table < R) (nodeLo : 128 ≤ t.node) (nodeFit : t.endAt < R)
    (pushLo : 128 ≤ push) (pushFit : push+6 < R) (low : t.low ≤ i) (hi : i < t.low+t.count) (size : t.low+t.count < R) (keyR : key < R)
    (apart : t.node+4 ≤ push ∨ push+6 ≤ t.node) (regs : input table push t s) (rank : s.mem 60=i) (read : s.mem (table+3*i)=key) :
    ∃ d,BEval R publish s 14 d ∧ d.mem 13=push+6 ∧
      NativeNumericFormation.wordsAt d.mem t.node (t.header i key) ∧
      NativeNumericFormation.wordsAt d.mem push ((t.left i).words++(t.right i).words) ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 3=s.mem 3 ∧ d.mem 9=s.mem 9 ∧ ∀j,128 ≤ j → outside t.node 4 j → outside push 6 j → d.mem j=s.mem j := by
  obtain ⟨r3,r10,r11,r12,r13⟩:=regs
  let a:=s.put 14 key
  let b:=a.put 15 (t.left i).node
  let c:=b.put 16 (t.right i).node
  have pkey : (atBucket (reg 60) 0).eval s.mem=table+3*i := by change s.mem 3+3*s.mem 60+0=_;rw [r3,rank,Nat.add_zero]
  have cap60 := atReg (R:=R) s (by decide) (by omega) rank
  have act0 : BEval R (.set 14 (.load (atBucket (reg 60) 0))) s 1 a := setVal s
    (fetch s _ (atBucketSmall r3 tableFit (by omega) _ cap60 0 (by omega)) pkey (by omega) read keyR)
    (by change s.mem ((atBucket (reg 60) 0).eval s.mem)=key;rw [pkey,read])
  have head : t.node+8*t.count+4 < R := nodeFit
  have leftFit : (t.left i).node < R := by change t.node+4 < R;omega
  have rightFit : (t.right i).node < R := by change t.node+4+8*(i-t.low)+4 < R;omega
  have a12 : a.mem 12=t.node := r12
  have b15 : b.mem 15=(t.left i).node := by simp [b,NatState.put]
  have b60 : b.mem 60=i := rank
  have b10 : b.mem 10=t.low := r10
  have act1 : BEval R (.set 15 (reg 12+4)) a 1 b := setVal a
    ⟨atReg a (by decide) (by omega) a12,by change 4 < R;omega⟩ (by change a.mem 12+4=t.node+4;rw [a12])
  have act2 : BEval R (.set 16 (reg 15+8*(reg 60-reg 10)+4)) b 1 c := setVal b
    ⟨⟨atReg b (by decide) leftFit b15,⟨by change 8 < R;omega,⟨atReg b (by decide) (by omega) b60,atReg b (by decide) (by omega) b10⟩⟩⟩,by change 4 < R;omega⟩
    (by change b.mem 15+8*(b.mem 60-b.mem 10)+4=t.node+4+8*(i-t.low)+4;rw [b15,b60,b10];rfl)
  have c12 : c.mem 12=t.node := r12
  have c14 : c.mem 14=key := by simp [c,b,a,NatState.put]
  have c15 : c.mem 15=(t.left i).node := b15
  have c16 : c.mem 16=(t.right i).node := by simp [c,NatState.put]
  have hdInputs (e : Expr) (mem : e∈headerExprs) : scalar e ∧ e.small R c.mem := by
    simp only [headerExprs,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨trivial,by change 1 < R;omega⟩
    · exact ⟨by norm_num [scalar,reg],atReg c (by decide) keyR c14⟩
    · exact ⟨by norm_num [scalar,reg],atReg c (by decide) leftFit c15⟩
    · exact ⟨by norm_num [scalar,reg],atReg c (by decide) rightFit c16⟩
  obtain ⟨u,hn,ui,uo,header,uframe⟩:=emit R t.node 12 0 headerExprs c (by decide) c12 nodeLo (by change t.node+0+4 < R;omega) hdInputs
  have ukeep (j : ℕ) (jlo : j < 64) : u.mem j=c.mem j := uframe j (.inl (by omega))
  have u13 : u.mem 13=push := (ukeep _ (by decide)).trans r13
  have u10 : u.mem 10=t.low := (ukeep _ (by decide)).trans r10
  have u11 : u.mem 11=t.count := (ukeep _ (by decide)).trans r11
  have u15 : u.mem 15=(t.left i).node := (ukeep _ (by decide)).trans c15
  have u16 : u.mem 16=(t.right i).node := (ukeep _ (by decide)).trans c16
  have u60 : u.mem 60=i := (ukeep _ (by decide)).trans rank
  have v10 := atReg (R:=R) u (by decide) (by omega) u10
  have v11 := atReg (R:=R) u (by decide) (by omega) u11
  have v60 := atReg (R:=R) u (by decide) (by omega) u60
  have ones : (1:Expr).small R u.mem := by change 1 < R;omega
  have queueInputs (e : Expr) (mem : e∈childrenExprs) : scalar e ∧ e.small R u.mem := by
    simp only [childrenExprs,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by norm_num [scalar,reg],v10⟩
    · exact ⟨by change 60 < 64 ∧ 10 < 64;decide,⟨v60,v10⟩⟩
    · exact ⟨by norm_num [scalar,reg],atReg u (by decide) leftFit u15⟩
    · exact ⟨by norm_num [scalar,reg],⟨v60,ones⟩⟩
    · exact ⟨by change (10 < 64 ∧ 11 < 64) ∧ (60 < 64 ∧ True);decide,⟨⟨v10,v11⟩,⟨v60,ones⟩⟩⟩
    · exact ⟨by norm_num [scalar,reg],atReg u (by decide) rightFit u16⟩
  obtain ⟨v,qn,vi,vo,queue,vframe⟩:=emit R push 13 0 childrenExprs u (by decide) u13 pushLo (by change push+0+6 < R;omega) queueInputs
  have v13 : v.mem 13=push := (vframe _ (.inl (by omega))).trans u13
  let d:=v.put 13 (push+6)
  have next : BEval R (.set 13 (reg 13+6)) v 1 d := setVal v
    ⟨atReg v (by decide) (by omega) v13,by change 6 < R;omega⟩ (by change v.mem 13+6=push+6;rw [v13])
  have words0 : headerExprs.map (Expr.eval c.mem)=t.header i key := by simp [headerExprs,Task.header,Expr.eval,c14,c15,c16]
  have words1 : childrenExprs.map (Expr.eval u.mem)=(t.left i).words++(t.right i).words := by
    simp [childrenExprs,Task.words,Task.left,Task.right,Expr.eval,Op.nat,u10,u15,u16,u60]
    constructor
    · change u.mem 60-u.mem 10=i-t.low;rw [u60,u10]
    · change u.mem 10+u.mem 11-(u.mem 60+1)=t.low+t.count-(i+1);rw [u10,u11,u60]
  rw [words0] at header
  rw [words1] at queue
  refine ⟨d,.seq act0 (.seq act1 (.seq act2 (.seq hn (.seq qn (.seq next (.skip _)))))),by simp [d,NatState.put],?_,?_,
    vi.trans ui,vo.trans uo,?_,?_,?_⟩
  · intro j hj
    have bound : j < 4 := hj
    have clear : outside (push+0) childrenExprs.length (t.node+j) := by change t.node+j < push ∨ push+6 ≤ t.node+j;omega
    exact (keep _ _ _ _ (by omega)).trans ((vframe _ clear).trans (by simpa using header j hj))
  · intro j hj
    exact (keep _ _ _ _ (by omega)).trans (by simpa using queue j hj)
  · exact (keep _ _ _ _ (by decide)).trans ((vframe _ (.inl (by omega))).trans (ukeep _ (by decide)))
  · exact (keep _ _ _ _ (by decide)).trans ((vframe _ (.inl (by omega))).trans (ukeep _ (by decide)))
  · intro j h out0 out1
    have base : c.mem j=s.mem j := (keep b 16 _ j (by omega)).trans ((keep a 15 _ j (by omega)).trans (keep s 14 _ j (by omega)))
    exact (keep _ _ _ _ (by omega)).trans ((vframe j (by change outside push 6 j;exact out1)).trans ((uframe j (by change outside t.node 4 j;exact out0)).trans base))

theorem solution : NativeErrataRoutingNode.Spec := by
  refine ⟨?_,?_⟩
  · intro σ table start push bs t s fit inputs heap
    obtain ⟨tableLo,tableFit,weightFit,nodeLo,nodeFit,pushLo,pushFit,size,keys,tableNode,tableQueue,apart⟩:=fit
    have room := nodeFit
    change t.node+8*t.count+4 < cap σ at room
    obtain ⟨r3,r10,r11,r12,r13⟩:=inputs
    have test : (reg 11).small (cap σ) s.mem ∧ (1:Expr).small (cap σ) s.mem := ⟨atReg _ (by decide) (by omega) r11,by change 1<cap σ;omega⟩
    by_cases zero : t.count=0
    · have args (e : Expr) (mem : e∈([0,0,0,0]:List Expr)) : scalar e ∧ e.small (cap σ) s.mem := by
        have eq : e=0 := by simpa using mem
        subst e;exact ⟨trivial,by change 0<cap σ;omega⟩
      obtain ⟨d,tr,di,doo,record,frame⟩:=emit (cap σ) t.node 12 0 ([0,0,0,0]:List Expr) s (by decide) r12 nodeLo (by change t.node+0+4<cap σ;omega) args
      have exec : BEval (cap σ) step s 5 d := .yes test (by change s.mem 11<1;rw [r11,zero];decide) tr
      refine ⟨5,d,by omega,exec,di.symm,doo.symm,frame _ (.inl (by omega)),frame _ (.inl (by omega)),?_⟩
      simp only [zero,if_true]
      exact ⟨(frame 13 (.inl (by omega))).trans r13,by simpa [Expr.eval] using record,fun i _ h=>frame i (by simpa using h)⟩
    · let f:=prefixWeight start bs t.low
      let l:=prefixWeight start bs (t.low+t.count)
      let q:=f+(l-f)/2
      let j:=t.low+t.count-1
      have low : t.low < bs.length := by omega
      have jFit : j < bs.length := by dsimp [j];omega
      have bfit : bs.length < cap σ := by omega
      have slotEq : j+1=t.low+t.count := by dsimp [j];omega
      obtain ⟨_,first,_,firstAfter⟩:=native_split_errata_buckets_by_weight.2.2.2 s.mem table start bs t.low low heap
      obtain ⟨_,last,cnt,lastAfter⟩:=native_split_errata_buckets_by_weight.2.2.2 s.mem table start bs j jFit heap
      have wf : f < cap σ := (prefixMono bs t.low bs.length (by omega) start).trans_lt weightFit
      have wl : l < cap σ := (prefixMono bs (t.low+t.count) bs.length size start).trans_lt weightFit
      have endEq : prefixWeight start bs j+bs[j].2=l := by rw [←lastAfter,slotEq]
      have plus : 0 < bs[t.low].2 := (keys _ (List.getElem_mem low)).2
      have mstrict : f < l := by
        have h:=prefixMono bs (t.low+1) (t.low+t.count) (by omega) start
        rw [firstAfter] at h
        change f+bs[t.low].2 ≤ l at h
        omega
      have ql : f ≤ q := by dsimp [q];omega
      have qr : q < l := by dsimp [q];omega
      obtain ⟨u,prep,u4,u60,u61,ui,uo,uf⟩:=prepareNode (cap σ) table f (prefixWeight start bs j) bs[j].2 push t s tableLo (by omega) (by omega) (by omega) wf
        (endEq.symm ▸ wl) ⟨r3,r10,r11,r12,r13⟩ first ⟨last,cnt⟩
      have pitch : u.mem 4=q := by rwa [endEq] at u4
      have hiFrame (i : ℕ) (lo : 128 ≤ i) : u.mem i=s.mem i := uf i (by simp;omega)
      have data : Ready table start q bs u := ⟨(uf _ (by decide)).trans r3,pitch,fun i hi=>(hiFrame _ (by omega)).trans (heap i hi)⟩
      obtain ⟨n,i,v,nt,run,il,ih,iq,qi,rank,_,bag,vi,vo,vf⟩:=native_split_errata_buckets_by_weight.1 σ table start q t.low t.count bs u tableLo tableFit weightFit
        (qr.trans wl) size ql qr data u60 u61
      have iFit : i < bs.length := by omega
      have source : v.mem (table+3*i)=bs[i].1 := (native_split_errata_buckets_by_weight.2.2.2 v.mem table start bs i iFit bag.2.2).1
      have hold (r : ℕ) (mh : Held r) (mf : r∉({4,7,8,60,61}:Finset ℕ)) : v.mem r=s.mem r := (vf r mh).trans (uf r mf)
      have preserved : input table push t v := ⟨bag.1,(hold 10 (by unfold Held NativeTerminalBisect.untouchedRegister;decide) (by decide)).trans r10,(hold 11 (by unfold Held NativeTerminalBisect.untouchedRegister;decide) (by decide)).trans r11,
        (hold 12 (by unfold Held NativeTerminalBisect.untouchedRegister;decide) (by decide)).trans r12,(hold 13 (by unfold Held NativeTerminalBisect.untouchedRegister;decide) (by decide)).trans r13⟩
      obtain ⟨d,pub,tail,header,child,di,doo,dt,dq,df⟩:=publishNode (cap σ) table push bs[i].1 i t v tableLo (by omega) nodeLo nodeFit pushLo pushFit il ih (by omega)
        (keys _ (List.getElem_mem iFit)).1 apart preserved rank source
      have execution : BEval (cap σ) live s (5+(n+14)) d := .seq prep (.seq run pub)
      have expr : ¬ (reg 11).eval s.mem < (1:Expr).eval s.mem := by change ¬s.mem 11 < 1;rw [r11];omega
      refine ⟨1+(5+(n+14)),d,by omega,.no test (Nat.le_of_not_gt expr) execution,(di.trans (vi.trans ui)).symm,(doo.trans (vo.trans uo)).symm,
        dt.trans (hold 3 (by unfold Held NativeTerminalBisect.untouchedRegister;decide) (by decide)),dq.trans (hold 9 (by unfold Held NativeTerminalBisect.untouchedRegister;decide) (by decide)),?_⟩
      simp only [zero,if_false]
      refine ⟨i,iFit,il,ih,iq,qi,tail,header,child,?_⟩
      intro r lo rNode rQueue
      exact (df r lo rNode rQueue).trans (hold r ⟨by omega,by unfold NativeTerminalBisect.untouchedRegister;omega⟩ (by simp;omega))
  · dsimp [NativeErrataRoutingNode.step,empty,live,prepare,publish,firstBoundary,lastBoundary,lastBucket,atBucket,NativeErrataRoutingNode.midpoint,NativeErrataWeightSplit.program,
     NativeTerminalBisect.seek,NativeTerminalBisect.step,NativeTerminalBisect.choose,NativeTerminalBisect.upper,compareRun,ending,field,
     emitFields,pointer,headerExprs,childrenExprs,cmds,Cmd.room,Expr.need,HSub.hSub,Sub.sub,HDiv.hDiv,Div.div]
    norm_num
