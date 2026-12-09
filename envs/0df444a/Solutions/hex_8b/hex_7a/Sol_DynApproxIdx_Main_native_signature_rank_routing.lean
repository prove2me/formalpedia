-- Prove2me | solution 1 for DynApproxIdx.Main.native_signature_rank_routing
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:34.264603+00:00
-- url     : https://prove2.me/submissions/0ec01792-7304-4d27-b4a8-c04f27cef9b3

import Definitions.hex_1f.hex_14.Def_DynApproxIdx_Main_NativeRankRouting

open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable MeasuredSequence RangeTree.RAM
open RangeTree.RAM.Expr (reg)

private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
private theorem labels {h t} (ok : Good orderOps h t) : (encode t).height=h ∧ (encode t).raw.entries=t.contents ∧
    (encode t).raw.entries.length=t.count := by
  induction ok with
  | leaf e => cases e; exact ⟨rfl,rfl,rfl⟩
  | @two _ a b ha hb ia ib =>
    refine ⟨congrArg Nat.succ ia.1,?_,?_⟩
    · change (encode a).raw.entries++(encode b).raw.entries=a.contents++b.contents
      rw [ia.2.1,ib.2.1]
    · change ((encode a).raw.entries++(encode b).raw.entries).length=a.count+b.count
      rw [List.length_append,ia.2.2,ib.2.2]
  | @three _ a b c ha hb hc ia ib ic =>
    refine ⟨congrArg Nat.succ ia.1,?_,?_⟩
    · change (encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)=(a.contents++b.contents)++c.contents
      rw [ia.2.1,ib.2.1,ic.2.1,List.append_assoc]
    · change ((encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)).length=a.count+b.count+c.count
      rw [List.length_append,List.length_append,ia.2.2,ib.2.2,ic.2.2,Nat.add_assoc]


private def Reads (B R top : ℕ) (s : NatState) (e : Expr) (x : Bin) : Prop := e.small R s.mem ∧ placed B R top s.mem (e.eval s.mem) x
private def Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.small R s.mem ∧ e.eval s.mem=x
private theorem forkInfo {B R top ar l r} (s : NatState) (cap : top<R) (cf : l.raw.entries.length<R) (af : ar<R)
    (root : placed B R top s.mem (s.mem 38) (.fork ar l r)) :
    Reads B R top s (cell 38 5) l ∧ Reads B R top s (cell 38 6) r ∧ Val R s (cell 38 1) l.raw.entries.length ∧ Val R s (cell 38 7) ar := by
  obtain ⟨hb,he,fields,pl,pr⟩ := root
  have lb := (before _ pl).2;have rb := (before _ pr).2
  have c1 : s.mem (s.mem 38+1)=l.raw.entries.length := fields 1
  have c7 : s.mem (s.mem 38+7)=ar := fields 7
  have check (j : ℕ) (js : j<R) (val : s.mem (s.mem 38+j)<R) : (cell 38 j).small R s.mem :=
    ⟨⟨⟨Or.inl (by decide),by omega⟩,js⟩,Or.inr (by change 128 ≤ s.mem 38+j;omega),val⟩
  exact ⟨⟨check 5 (by omega) (by omega),pl⟩,⟨check 6 (by omega) (by omega),pr⟩,
    ⟨check 1 (by omega) (by omega),c1⟩,⟨check 7 (by omega) (by omega),c7⟩⟩
private theorem midInfo {B R top a b c} (s : NatState) (cap : top<R) (af : a.raw.entries.length<R) (bf : b.raw.entries.length<R)
    (root : placed B R top s.mem (s.mem 38) (.fork 3 a (.fork 2 b c))) :
    Reads B R top s (innerCell 38 5) b ∧ Reads B R top s (innerCell 38 6) c ∧ Val R s (innerCell 38 1) b.raw.entries.length := by
  have start := before _ root
  obtain ⟨sm,hb,he,fields,pl,pr⟩ := (forkInfo s cap af (by omega) root).2.1
  have lb := (before _ pl).2;have rb := (before _ pr).2
  have c1 : s.mem ((cell 38 6).eval s.mem+1)=b.raw.entries.length := fields 1
  have check (j : ℕ) (js : j<R) (val : s.mem ((cell 38 6).eval s.mem+j)<R) : (innerCell 38 j).small R s.mem :=
    ⟨⟨sm,js⟩,Or.inr (by change 128 ≤ (cell 38 6).eval s.mem+j;omega),val⟩
  exact ⟨⟨check 5 (by omega) (by omega),pl⟩,⟨check 6 (by omega) (by omega),pr⟩,⟨check 1 (by omega) (by omega),c1⟩⟩
private theorem bind {B R top} (s : NatState) (e : Expr) (index : ℕ) (x : Bin) (r : Reads B R top s e x) (ix : index<R) :
    ∃ d : NatState,BEval R (bindRankChoice e index) s 2 d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 35=s.mem 35 ∧ d.mem 37=index ∧ placed B R top d.mem (d.mem 36) x ∧ ∀j,j≠36 → j≠37 → d.mem j=s.mem j := by
  let u := s.put 36 (e.eval s.mem)
  let d := u.put 37 index
  have keep (j : ℕ) (h36 : j≠36) (h37 : j≠37) : d.mem j=s.mem j := by simp [d,u,NatState.put,Function.update_of_ne,h36,h37]
  refine ⟨d,.seq (.set r.1) (.set ix),rfl,rfl,keep 35 (by decide) (by decide),by simp [d,NatState.put],?_,keep⟩
  rw [show d.mem 36=e.eval s.mem by simp [d,u,NatState.put]];exact monotonePlaced _ r.2 le_rfl (fun j hj _ => keep j (by omega) (by omega))
private theorem reduceRank {R B top : ℕ} (s : NatState) (n k : ℕ) (x : Bin) (e : Expr)
    (v : Val R s e k) (reg : s.mem 35=n) (nf : n<R) (root : placed B R top s.mem (s.mem 38) x) :
    ∃d : NatState,BEval R (.set 35 (Expr.reg 35-e)) s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 35=n-k ∧ placed B R top d.mem (d.mem 38) x ∧ ∀j,j≠35 → d.mem j=s.mem j := by
  let d := s.put 35 (n-k)
  have keep (j : ℕ) (hj : j≠35) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne hj]
  have val : (Expr.reg 35-e).eval s.mem=n-k := by change s.mem 35-e.eval s.mem=n-k;rw [reg,v.2]
  have act : BEval R (.set 35 (Expr.reg 35-e)) s 1 d := by
    change BEval _ _ _ _ (s.put 35 (n-k));rw [←val];exact .set ⟨⟨Or.inl (by decide),by omega⟩,v.1⟩
  refine ⟨d,act,rfl,rfl,by simp [d,NatState.put],?_,keep⟩
  rw [keep 38 (by decide)];exact monotonePlaced _ root le_rfl (fun j hj _ => keep j (by omega))

private structure Chosen (B R top : ℕ) (s d : NatState) (p : RankPick) : Prop where
  input : d.input=s.input
  output : d.output=s.output
  rank : d.mem 35=p.rank
  slot : d.mem 37=p.slot
  child : placed B R top d.mem (d.mem 36) (encode p.tree)
  frame : ∀j,j≠35 → j≠36 → j≠37 → d.mem j=s.mem j
private def Choice (B R top limit : ℕ) (cmd : Cmd) (s : NatState) (p : RankPick) :=
  ∃ (cost : ℕ) (d : NatState),cost≤limit ∧ BEval R cmd s cost d ∧ Chosen B R top s d p
private theorem bindChoice {B R top} (s : NatState) (e : Expr) (k n : ℕ) (x : Node) (nf : s.mem 35=n)
    (r : Reads B R top s e (encode x)) (ix : k<R) : Choice B R top 2 (bindRankChoice e k) s ⟨x,n,k⟩ := by
  obtain ⟨d,a,i,o,rank,slot,child,frame⟩ := bind s e k _ r ix
  exact ⟨2,d,by decide,a,⟨i,o,rank.trans nf,slot,child,fun j _ => frame j⟩⟩
private theorem yesChoice {B R top limit a b x y s p} (sm : a.small R s.mem ∧ b.small R s.mem)
    (test : a.eval s.mem<b.eval s.mem) (branch : Choice B R top limit x s p) :
    Choice B R top (1+limit) (.ifLt a b x y) s p := by
  obtain ⟨c,d,t,run,out⟩ := branch;exact ⟨_,d,by omega,.yes sm test run,out⟩
private theorem noChoice {B R top limit a b x y s p} (sm : a.small R s.mem ∧ b.small R s.mem)
    (test : b.eval s.mem≤a.eval s.mem) (branch : Choice B R top limit y s p) :
    Choice B R top (1+limit) (.ifLt a b x y) s p := by
  obtain ⟨c,d,t,run,out⟩ := branch;exact ⟨_,d,by omega,.no sm test run,out⟩
private theorem prefixChoice {B R top limit cmd a s u p} (step : BEval R a s 1 u) (ui : u.input=s.input)
    (uo : u.output=s.output) (uf : ∀j,j≠35 → u.mem j=s.mem j) (branch : Choice B R top limit cmd u p) :
    Choice B R top (1+limit) (.seq a cmd) s p := by
  obtain ⟨n,d,nt,run,z⟩ := branch
  exact ⟨_,d,by omega,.seq step run,⟨z.input.trans ui,z.output.trans uo,z.rank,z.slot,z.child,
    fun j n35 n36 n37 => (z.frame j n35 n36 n37).trans (uf j n35)⟩⟩
private theorem widen {B R top m n cmd s p} (g : Choice B R top m cmd s p) (le : m≤n) : Choice B R top n cmd s p := by
  obtain ⟨c,d,t,run,p⟩ := g;exact ⟨c,d,by omega,run,p⟩
private theorem remainingThree {B R top} (s : NatState) (a b c : Node) (n : ℕ) (atR : s.mem 35=n) (cap : top<R) (nf : n<R)
    (af : (encode a).raw.entries.length<R) (bf : (encode b).raw.entries.length=b.count) (cf : b.count<R)
    (root : placed B R top s.mem (s.mem 38) (.fork 3 (encode a) (.fork 2 (encode b) (encode c)))) :
    Choice B R top 4 middleOrLast s (if n≤b.count then ⟨b,n,1⟩ else ⟨c,n-b.count,2⟩) := by
  obtain ⟨middle,last,val⟩ := midInfo s cap af (by omega) root
  have atB : Val R s (innerCell 38 1) b.count := bf ▸ val
  have reg : (Expr.reg 35).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  have big := before _ root
  by_cases inside : n≤b.count
  · rw [if_pos inside]
    exact widen (noChoice (a:=innerCell 38 1) (b:=Expr.reg 35) ⟨atB.1,reg⟩ (by change s.mem 35≤_;rw [atB.2];omega)
      (bindChoice s _ 1 n b atR middle (by omega))) (by decide)
  · rw [if_neg inside]
    obtain ⟨u,sub,ui,uo,u35,rt,uf⟩ := reduceRank s n b.count _ _ atB atR nf root
    have read := (midInfo u cap af (by omega) rt).2.1
    exact yesChoice (a:=innerCell 38 1) (b:=Expr.reg 35) ⟨atB.1,reg⟩ (by change _<s.mem 35;rw [atB.2];omega)
      (prefixChoice sub ui uo uf (bindChoice u _ 2 (n-b.count) c u35 read (by omega)))

private theorem chooseRun {B R top h} (s : NatState) (t : Node) (n : ℕ) (g : Good orderOps (h+1) t)
    (atR : s.mem 35=n) (cap : top<R) (width : t.count<R) (nf : n<R) (root : placed B R top s.mem (s.mem 38) (encode t)) :
    Choice B R top 7 chooseRankChild s (rankChild n t) := by
  have big := before _ root
  have reg : (Expr.reg 35).small R s.mem := ⟨Or.inl (by decide),by omega⟩
  cases g with
  | @two _ a b ag bg =>
    change a.count+b.count<R at width
    have ac := (labels ag).2.2
    have root' : placed B R top s.mem (s.mem 38) (.fork 2 (encode a) (encode b)) := root
    obtain ⟨l,r,cnt,deg⟩ := forkInfo s cap (by omega) (by omega) root'
    have val : Val R s (cell 38 1) a.count := ac ▸ cnt
    by_cases inside : n≤a.count
    · simp only [pair,rankChild,if_pos inside]
      exact widen (noChoice (a:=cell 38 1) (b:=Expr.reg 35) ⟨val.1,reg⟩ (by change s.mem 35≤_;rw [val.2];omega)
        (bindChoice s _ 0 n a atR l (by omega))) (by decide)
    · simp only [pair,rankChild,if_neg inside]
      obtain ⟨u,sub,ui,uo,u35,rt,uf⟩ := reduceRank s n a.count _ _ val atR nf root'
      obtain ⟨_,r,_,deg⟩ := forkInfo u cap (by omega) (by omega) rt
      have right : Choice B R top 3 pastFirstChild u ⟨b,n-a.count,2⟩ :=
        yesChoice (a:=cell 38 7) (b:=3) ⟨deg.1,by change 3<R;omega⟩ (by rw [deg.2];change 2<3;decide)
          (bindChoice u _ 2 _ b u35 r (by omega))
      exact widen (yesChoice (a:=cell 38 1) (b:=Expr.reg 35) ⟨val.1,reg⟩ (by change _<s.mem 35;rw [val.2];omega)
        (prefixChoice sub ui uo uf right)) (by decide)
  | @three _ a b c ag bg cg =>
    change a.count+b.count+c.count<R at width
    have ac := (labels ag).2.2
    have bc := (labels bg).2.2
    have root' : placed B R top s.mem (s.mem 38) (.fork 3 (encode a) (.fork 2 (encode b) (encode c))) := root
    obtain ⟨l,r,cnt,deg⟩ := forkInfo s cap (by omega) (by omega) root'
    have val : Val R s (cell 38 1) a.count := ac ▸ cnt
    by_cases inside : n≤a.count
    · simp only [triple,rankChild,if_pos inside]
      exact widen (noChoice (a:=cell 38 1) (b:=Expr.reg 35) ⟨val.1,reg⟩ (by change s.mem 35≤_;rw [val.2];omega)
        (bindChoice s _ 0 n a atR l (by omega))) (by decide)
    · simp only [triple,rankChild,if_neg inside]
      obtain ⟨u,sub,ui,uo,u35,rt,uf⟩ := reduceRank s n a.count _ _ val atR nf root'
      obtain ⟨_,_,_,deg⟩ := forkInfo u cap (by omega) (by omega) rt
      have right : Choice B R top 5 pastFirstChild u (if n-a.count≤b.count then ⟨b,n-a.count,1⟩ else ⟨c,n-a.count-b.count,2⟩) :=
        noChoice (a:=cell 38 7) (b:=3) ⟨deg.1,by change 3<R;omega⟩ (by rw [deg.2];change 3≤3;decide)
          (remainingThree u a b c _ u35 cap (by omega) (by omega) bc (by omega) rt)
      exact yesChoice (a:=cell 38 1) (b:=Expr.reg 35) ⟨val.1,reg⟩ (by change _<s.mem 35;rw [val.2];omega)
        (prefixChoice sub ui uo uf right)
private theorem transferRead {p R} {m m' : ℕ → ℕ} (same : ∀ i, i<p → m' i=m i)
    (e : Expr) (ok : SafeRead p m e) (small : e.small R m) :
    e.eval m'=e.eval m ∧ SafeRead p m' e ∧ e.small R m' := by
  induction e with
  | lit => exact ⟨rfl,trivial,small⟩
  | reg r => exact ⟨same _ ok,ok,small.1,by simpa [same _ ok] using small.2⟩
  | load a ih =>
    obtain ⟨eq,read,fit⟩ := ih ok.1 small.1
    exact ⟨by simp [Expr.eval,eq,same _ ok.2],⟨read,eq ▸ ok.2⟩,fit,eq ▸ small.2.1,by simpa [eq,same _ ok.2] using small.2.2⟩
  | bin op a b ia ib =>
    have ⟨eq,ra,sa⟩ := ia ok.1 small.1
    have ⟨eb,rb,sb⟩ := ib ok.2 small.2
    exact ⟨by simp [Expr.eval,eq,eb],⟨ra,rb⟩,sa,sb⟩
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)];omega
private theorem emit_run (R p dst j : ℕ) (ls : List Expr) (s : NatState)
    (dstSmall : dst<64) (base : s.mem dst=p) (big : 128 ≤ p) (space : p+j+ls.length<R)
    (valid : ∀ e∈ls, SafeRead p s.mem e ∧ e.small R s.mem) :
    ∃ t, BEval R (emitFields dst j ls) s ls.length t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ i, t.mem i=extend s.mem (p+j) (ls.map (Expr.eval s.mem)) i := by
  induction ls generalizing s j with
  | nil => exact ⟨s,.skip _,rfl,rfl,fun i => by simp [extend]⟩
  | cons e es ih =>
    let u := s.put (p+j) (e.eval s.mem)
    have preserve (i : ℕ) (h : i<p) : u.mem i=s.mem i := by
      simp [u,NatState.put,Function.update_of_ne (by omega : i≠p+j)]
    have get (a : Expr) (ha : a∈es) := transferRead (R:=R) preserve a
      (valid a (by simp [ha])).1 (valid a (by simp [ha])).2
    have b : u.mem dst=p := (preserve _ (by omega)).trans base
    have len : p+(j+1)+es.length < R := by simpa [Nat.add_assoc,Nat.add_comm 1] using space
    obtain ⟨v,tr,vin,vout,vm⟩ := ih (j+1) u b len (fun a ha => (get a ha).2)
    have ptr : (pointer dst j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,base]
    have store : BEval R (.store (pointer dst j) e) s 1 u := by
      dsimp [u];rw [←ptr];apply Executes.store
      · exact ⟨⟨Or.inl dstSmall,by omega⟩,by change j<R;omega⟩
      · exact Or.inr (by rw [ptr];omega)
      · exact (valid _ (by simp)).2
    have run : BEval R (emitFields dst j (e::es)) s (1+es.length) v := .seq store tr
    refine ⟨v,by simpa [Nat.add_comm] using run,vin,vout,?_⟩
    intro i
    have ms : es.map (Expr.eval u.mem) = es.map (Expr.eval s.mem) :=
      List.map_congr_left (fun a ha => (get a ha).1)
    rw [vm,ms,show p+(j+1)=p+j+1 by omega]
    exact fresh_cons _ _ _ _ _

private theorem stackMove {B R top later m m' p} (xs : List (Node×ℕ)) (ok : rankStack B R top m p xs)
    (le : top≤later) (same : ∀j,128 ≤ j → j<top → m' j=m j) : rankStack B R later m' p xs := by
  induction xs generalizing p with
  | nil => exact ok
  | cons a ts ih =>
    obtain ⟨tree,slot⟩ := a
    obtain ⟨hb,he,tag,h,s⟩ := ok
    refine ⟨hb,by omega,(same _ (by omega) (by omega)).trans tag,?_,?_⟩
    · rw [same (p+1) (by omega) (by omega)];exact monotonePlaced _ h le same
    · rw [same p hb (by omega)];exact ih s
private theorem stackFits {B R top m p} (xs : List (Node×ℕ)) (ok : rankStack B R top m p xs) : p≤top := by
  cases xs with | nil => change p=0 at ok;omega | cons a es => exact (Nat.le_add_right p 3).trans ok.2.1

private theorem push {R B top} (s : NatState) (x y : Node) (ps : List (Node×ℕ)) (slot : ℕ) (cap : top+3<R)
    (free : s.mem 6=top) (slotEq : s.mem 37=slot) (slotFit : slot<R) (old : placed B R top s.mem (s.mem 38) (encode x))
    (child : placed B R top s.mem (s.mem 36) (encode y)) (stack : rankStack B R top s.mem (s.mem 34) ps) :
    ∃ d : NatState,BEval R pushRankFrame s 6 d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+3 ∧
      placed B R (top+3) d.mem (d.mem 38) (encode y) ∧ rankStack B R (top+3) d.mem (d.mem 34) ((x,slot)::ps) ∧
      ∀j,j≠6 → j≠34 → j≠38 → (j<top ∨ top+3≤j) → d.mem j=s.mem j := by
  have p := before _ old
  have q := before _ child
  have stk := stackFits ps stack
  have big : 128 ≤ top := by omega
  have valid : ∀e∈rankFrameFields,SafeRead top s.mem e ∧ e.small R s.mem := by
    intro e he;simp [rankFrameFields] at he
    rcases he with rfl|rfl|rfl
    all_goals exact ⟨by change _<top;omega,Or.inl (by decide),by omega⟩
  obtain ⟨u,stores,ui,uo,mem⟩ := emit_run R top 6 0 rankFrameFields s (by decide) free big cap valid
  change ∀i,u.mem i=extend s.mem top [s.mem 34,s.mem 38,s.mem 37] i at mem
  have uf (j : ℕ) (range : j<top ∨ top+3≤j) : u.mem j=s.mem j := by
    rw [mem]
    rcases range with lt|le
    · simp [extend,show ¬ top≤j by omega]
    · have h : [s.mem 34,s.mem 38,s.mem 37].length≤j-top := by change 3≤j-top;omega
      simp [extend,show top≤j by omega,List.getElem?_eq_none h]
  have w0 : u.mem top=s.mem 34 := by simp [mem,extend]
  have w1 : u.mem (top+1)=s.mem 38 := by simp [mem,extend]
  have w2 : u.mem (top+2)=s.mem 37 := by simp [mem,extend]
  let a := u.put 34 top
  let b := a.put 6 (top+3)
  let d := b.put 38 (s.mem 36)
  have tail (j : ℕ) (j6 : j≠6) (j34 : j≠34) (j38 : j≠38) : d.mem j=u.mem j := by
    simp [d,b,a,NatState.put,Function.update_of_ne,j6,j34,j38]
  have keep (j : ℕ) (j6 : j≠6) (j34 : j≠34) (j38 : j≠38) (range : j<top ∨ top+3≤j) : d.mem j=s.mem j := (tail j j6 j34 j38).trans (uf j range)
  have heap (j : ℕ) (hj : 128 ≤ j) (ht : j<top) : d.mem j=s.mem j := keep j (by omega) (by omega) (by omega) (Or.inl ht)
  have u6 := (uf 6 (Or.inl (by omega))).trans free
  have a6 : a.mem 6=top := by simp [a,NatState.put,u6]
  have b36 : b.mem 36=s.mem 36 := by simp [b,a,NatState.put,uf 36 (Or.inl (by omega))]
  have one : BEval R (.set 34 (reg 6)) u 1 a := by change BEval _ _ _ _ (u.put 34 top);rw [←u6];exact .set ⟨Or.inl (by decide),by omega⟩
  have two : BEval R (.set 6 (reg 6+3)) a 1 b := by change BEval _ _ _ _ (a.put 6 (top+3));rw [←a6];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 3<R;omega⟩
  have three : BEval R (.set 38 (reg 36)) b 1 d := by change BEval _ _ _ _ (b.put 38 (s.mem 36));rw [←b36];exact .set ⟨Or.inl (by decide),by omega⟩
  refine ⟨d,.seq stores (.seq one (.seq two three)),ui,uo,by simp [d,b,NatState.put],?_,?_,keep⟩
  · rw [show d.mem 38=s.mem 36 by simp [d,NatState.put]];exact monotonePlaced _ child (by omega) heap
  · rw [show d.mem 34=top by simp [d,b,a,NatState.put]]
    refine ⟨big,le_rfl,?_,?_,?_⟩
    · exact (tail _ (by omega) (by omega) (by omega)).trans (w2.trans slotEq)
    · rw [tail _ (by omega) (by omega) (by omega),w1];exact monotonePlaced _ old (by omega) heap
    · rw [tail _ (by omega) (by omega) (by omega),w0];exact stackMove ps stack (by omega) heap

private theorem next {h} (n : ℕ) (t : Node) (ok : Good orderOps (h+1) t) :
    let ch := rankChild n t
    Good orderOps h ch.tree ∧ ch.slot≤2 ∧ ch.rank≤n ∧ ch.tree.count≤t.count := by
  cases ok with
  | @two _ a b ag bg =>
    by_cases q : n≤a.count
    · simp only [pair,rankChild,if_pos q]; exact ⟨ag,by decide,le_rfl,by change a.count≤a.count+b.count;omega⟩
    · simp only [pair,rankChild,if_neg q]; exact ⟨bg,by decide,by omega,by change b.count≤a.count+b.count;omega⟩
  | @three _ a b c ag bg cg =>
    by_cases q : n≤a.count
    · simp only [triple,rankChild,if_pos q]; exact ⟨ag,by decide,le_rfl,by change a.count≤a.count+b.count+c.count;omega⟩
    · by_cases w : n-a.count≤b.count
      · simp only [triple,rankChild,if_neg q,if_pos w]; exact ⟨bg,by decide,by omega,by change b.count≤a.count+b.count+c.count;omega⟩
      · simp only [triple,rankChild,if_neg q,if_neg w]; exact ⟨cg,by decide,by omega,by change c.count≤a.count+b.count+c.count;omega⟩
private theorem tag {B R top h} (s : NatState) (t : Node) (ok : Good orderOps h t) (cap : top<R)
    (root : placed B R top s.mem (s.mem 38) (encode t)) : Val R s (cell 38 0) (if h=0 then 0 else 1) := by
  have p := before _ root
  have k : s.mem (s.mem 38+0)=(if h=0 then 0 else 1) := by
    cases ok with
    | leaf x => obtain ⟨k,n⟩ := x;exact root.2.2.1 0
    | two => exact root.2.2.1 0
    | three => exact root.2.2.1 0
  refine ⟨⟨⟨⟨Or.inl (by decide),by omega⟩,by change 0<R;omega⟩,Or.inr (by change 128 ≤ s.mem 38+0;omega),?_⟩,k⟩
  change s.mem (s.mem 38+0)<R;rw [k];split <;> omega

private theorem loop {R B} (h : ℕ) (top n : ℕ) (t : Node) (ps : List (Node×ℕ)) (s : NatState)
    (cap : top+3*h<R) (cf : t.count<R) (nf : n<R) (good : Good orderOps h t) (free : s.mem 6=top) (nr : s.mem 35=n)
    (root : placed B R top s.mem (s.mem 38) (encode t)) (st : rankStack B R top s.mem (s.mem 34) ps) :
    let route := rankRoute h t n
    ∃ (cost : ℕ) (d : NatState),cost≤14*h+1 ∧ BEval R rankDescent s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+3*h ∧ d.mem 35=route.rank ∧ placed B R (top+3*h) d.mem (d.mem 38) (encode route.focus) ∧
      rankStack B R (top+3*h) d.mem (d.mem 34) (route.parents++ps) ∧
      ∀j,j∉rankRegs → (j<top ∨ top+3*h≤j) → d.mem j=s.mem j := by
  obtain ⟨sm,k⟩ := tag s t good (by omega) root
  induction h generalizing top n t ps s with
  | zero =>
    exact ⟨1,s,by decide,.stop ⟨by change 0<R;omega,sm⟩ (by rw [k];change 0≤0;decide),rfl,rfl,free,nr,root,st,fun _ _ _ => rfl⟩
  | succ h ih =>
    have lim := before _ root
    have big : 128 ≤ top := by omega
    obtain ⟨m,u,mt,choose,ch⟩ := chooseRun s t n good nr (by omega) cf nf root
    have uf (j : ℕ) (j35 : j≠35) (j36 : j≠36) (j37 : j≠37) := ch.frame j j35 j36 j37
    have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : u.mem j=s.mem j := uf j (by omega) (by omega) (by omega)
    have old : placed B R top u.mem (u.mem 38) (encode t) := by rw [uf 38 (by decide) (by decide) (by decide)];exact monotonePlaced _ root le_rfl heap
    have ust : rankStack B R top u.mem (u.mem 34) ps := by rw [uf 34 (by decide) (by decide) (by decide)];exact stackMove _ st le_rfl heap
    obtain ⟨cg,slot,rank,pop⟩ := next n t good
    obtain ⟨v,push,vi,vo,v6,child,stk,frame⟩ := push u t _ ps _ (by omega)
      ((uf 6 (by decide) (by decide) (by decide)).trans free) ch.slot (by omega) old ch.child ust
    have v35 := (frame 35 (by decide) (by decide) (by decide) (Or.inl (by omega))).trans ch.rank
    have cap' : top+3+3*h<R := by omega
    have ts := tag v _ cg (by omega) child
    obtain ⟨c,d,ct,tail,di,do',d6,d35,dp,ds,df⟩ := ih (top+3) _ _ _ v cap' (by omega) (by omega) cg v6 v35 child stk ts.1 ts.2
    have total : top+3+3*h=top+3*(h+1) := by omega
    let route := rankRoute h (rankChild n t).tree (rankChild n t).rank
    refine ⟨_,d,by omega,.more ⟨by change 0<R;omega,sm⟩ (by rw [k];change 0<1;decide) (.seq choose push) tail,di.trans (vi.trans ch.input),
      do'.trans (vo.trans ch.output),d6.trans total,d35,?_,?_,?_⟩
    · simpa [rankRoute,total] using dp
    · simpa [rankRoute,total,List.append_assoc] using ds
    · intro j nr range
      simp [rankRegs] at nr
      exact (df _ (by simp [rankRegs];tauto) (by omega)).trans ((frame _ (by tauto) (by tauto) (by tauto) (by omega)).trans
        (uf j (by tauto) (by tauto) (by tauto)))

theorem solution : NativeRankRoutingSpec := by
  refine ⟨fun R B top n h t ps s => loop (R:=R) (B:=B) h top n t ps s,?_⟩
  dsimp [rankDescent,pushRankFrame,rankFrameFields,emitFields,chooseRankChild,pastFirstChild,middleOrLast,bindRankChoice,innerCell,cell,pointer,Cmd.room,Expr.need]
  decide
