-- Prove2me | solution 1 for DynApproxIdx.Main.native_assemble_dictionary_plane
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:43:56.879807+00:00
-- url     : https://prove2.me/submissions/2cfb8690-38e3-4d70-a9d3-37ce34071969

import Definitions.hex_15.hex_a7.Def_DynApproxIdx_Main_AnchorPlaneAssembly
import Theorems.hex_77.hex_d0.Thm_DynApproxIdx_Main_native_anchor_cartesian_rows
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.AnchorCartesianRows DynApproxIdx.Main.AnchorTerminalPostings DynApproxIdx.Main.AnchorPlaneAssembly
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private def built (A B:ℕ→List ℕ) (n:ℕ):=TerminalPairs.points (List.range n) A B
private def sideBank (o i:ℕ):=o+2*i
private theorem plusOne (A B:ℕ→List ℕ) (n:ℕ):
    built A B (n+1)=built A B n++TerminalPairs.points [n] (fun _=>A n) (fun _=>B n):=by simp [built,TerminalPairs.points,List.range_succ]
private theorem lenStep (A B:ℕ→List ℕ) (n:ℕ):
    (built A B (n+1)).length=(built A B n).length+(A n).length*(B n).length:=by
  rw [plusOne,List.length_append]
  congr 1
  simp [TerminalPairs.points,List.length_flatMap,List.map_const',List.sum_replicate]
private theorem monotone (A B:ℕ→List ℕ):Monotone (fun n=>(built A B n).length):=by
  apply monotone_nat_of_le_succ;intro n;rw [lenStep];omega
private theorem high (b k a:ℕ):128 ≤ cell b k a:=by unfold cell;omega
private def OutsideTables (base plane spans j:ℕ):=128 ≤ j ∧ ∀a,j≠cell base plane a ∧ j≠cell base (plane+1) a ∧ j≠cell base spans a
private structure Conf (R b bank o sp dom:ℕ) (A B:ℕ→List ℕ):Prop where
  large:128<R
  base:b<R
  bankFit:bank<R
  origin:o<R
  dir:sp<R
  domain:dom<R
  sep:sp≠bank ∧ sp≠bank+1
  independent:∀ i < dom,let k:=sideBank o i
    bank≠k ∧ bank≠k+1 ∧ bank+1≠k ∧ bank+1≠k+1 ∧ sp≠k ∧ sp≠k+1
  axesFit:∀ i < dom,sideBank o i+1<R
  lengths:∀ i < dom,(A i).length<R ∧ (B i).length<R
  coords:∀ i < dom,(∀x∈A i,x<R) ∧ (∀y∈B i,y<R)
  total:(built A B dom).length<R
private structure State (b bank o sp dom i:ℕ) (A B:ℕ→List ℕ) (s:NatState) : Prop where
  base:s.mem 59=b
  table:s.mem 58=bank
  orig:s.mem 37=o
  spanTable:s.mem 38=sp
  total:s.mem 39=dom
  pos:s.mem 63=i
  left_:prefixLists b o 0 dom s A
  right_:prefixLists b o 1 dom s B
  rows:Rows b bank s.mem (built A B i)
  spans:directories b sp s i A B
private def planned (s:NatState) (b sp k i xn yn row:ℕ):NatState :=
  let v:=(((s.put 49 k).put 45 xn).put 46 yn).put 53 i
  (v.put (span b sp i 0) row).put (span b sp i 1) (xn*yn)
private theorem assign {R r x:ℕ} {s:NatState} (e:Expr) (ok:e.small R s.mem) (eq:e.eval s.mem=x):
    BEval R (.set r e) s 1 (s.put r x):=by rw [←eq];exact .set ok
private theorem store {R j x:ℕ} {s:NatState} {p v:Expr} (ps:p.small R s.mem) (vs:v.small R s.mem)
    (ep:p.eval s.mem=j) (ev:v.eval s.mem=x) (big:128 ≤ j):BEval R (.store p v) s 1 (s.put j x):=by
  rw [←ep,←ev];exact .store ps (Or.inr (ep ▸ big)) vs
private theorem loadCount {R b k n:ℕ} (a:NatState) (sel:Expr) (rb:a.mem 59=b) (base:b<R) (rk:sel.eval a.mem=k)
    (ok:sel.small R a.mem) (large:128<R) (word:a.mem (countCell b k)=n) (fit:n<R):
    (Expr.load (physical sel 127)).small R a.mem ∧ (Expr.load (physical sel 127)).eval a.mem=n:=by
  let p:=physical sel 127
  have ep:p.eval a.mem=countCell b k:=by simp [p,physical,countCell,cell,Expr.eval,Op.nat,rb,rk]
  have sp:p.small R a.mem:=⟨⟨⟨Or.inl (by decide),rb ▸ base⟩,large⟩,ok,by change 127<R;omega⟩
  have data:a.mem (p.eval a.mem)=n:=ep ▸ word
  exact ⟨⟨sp,Or.inr (ep ▸ high ..),data ▸ fit⟩,data⟩
private theorem planRun {R b bank o sp dom i:ℕ} {A B:ℕ→List ℕ} {s:NatState}
    (cfg:Conf R b bank o sp dom A B) (st:State b bank o sp dom i A B s) (inside:i<dom):
    let k:=sideBank o i
    let row:=(built A B i).length
    let xn:=(A i).length
    let yn:=(B i).length
    let z:=planned s b sp k i xn yn row
    BEval R plan s 6 z ∧ z.mem 49=k ∧ z.mem 45=xn ∧ z.mem 46=yn ∧ z.mem 53=i ∧
      z.mem (span b sp i 0)=row ∧ z.mem (span b sp i 1)=xn*yn ∧ z.input=s.input ∧ z.output=s.output ∧
      ∀j,j≠49 → j≠45 → j≠46 → j≠53 → j≠span b sp i 0 → j≠span b sp i 1 → z.mem j=s.mem j:=by
  intro k row xn yn z
  let a:=s.put 49 k
  let d:=a.put 45 xn
  let e:=d.put 46 yn
  let t:=e.put 53 i
  let u:=t.put (span b sp i 0) row
  have hi:i<R:=inside.trans cfg.domain
  have big:=cfg.large
  have capK:k+1<R:=cfg.axesFit i inside
  have xf:xn<R:=(cfg.lengths i inside).1
  have yf:yn<R:=(cfg.lengths i inside).2
  have capRows:=cfg.total
  have upto:row<R:=(monotone A B inside.le).trans_lt capRows
  have one:BEval R (.set 49 (reg 37+2*reg 63)) s 1 a:=by
    apply assign (reg 37+2*reg 63) ⟨⟨Or.inl (by decide),st.orig ▸ cfg.origin⟩,by change 2<R;omega,Or.inl (by decide),st.pos ▸ hi⟩
    change s.mem 37+2*s.mem 63=k;rw [st.pos,st.orig];rfl
  have a49:a.mem 49=k:=by simp [a,NatState.put]
  have wa:a.mem (countCell b k)=xn:=by
    have ge:=high b k 127
    have orig: s.mem (countCell b k)=xn:=by simpa [k,sideBank,handle] using (st.left_ i inside).1
    simpa [a,NatState.put,Function.update_of_ne (by change cell b k 127≠49;omega : countCell b k≠49)] using orig
  have ab:a.mem 59=b:=by simpa [a,NatState.put] using st.base
  obtain ⟨ox,ex⟩:=loadCount a (reg 49) ab cfg.base a49 ⟨Or.inl (by decide),a49 ▸ (by omega)⟩ big wa xf
  have two:BEval R (.set 45 (.load (physical (reg 49) 127))) a 1 d:=assign _ ox ex
  have d49:d.mem 49=k:=by simp [a,d,NatState.put]
  have db:d.mem 59=b:=by simpa [a,d,NatState.put] using st.base
  have wd:d.mem (countCell b (k+1))=yn:=by
    have ge:=high b (k+1) 127
    have orig:s.mem (countCell b (k+1))=yn:=by simpa [k,sideBank,handle] using (st.right_ i inside).1
    have neq (r:ℕ) (hr:r<64):countCell b (k+1)≠r:=by unfold countCell;omega
    simpa [a,d,NatState.put,Function.update_of_ne (neq _ (by decide : 45<64)),Function.update_of_ne (neq _ (by decide : 49<64))] using orig
  obtain ⟨oy,ey⟩:=loadCount d (reg 49+1) db cfg.base (by change d.mem 49+1=k+1;rw [d49])
    ⟨⟨Or.inl (by decide),d49 ▸ (by omega)⟩,by change 1<R;omega⟩ big wd yf
  have three:BEval R (.set 46 (.load (physical (reg 49+1) 127))) d 1 e:=assign _ oy ey
  have e63:e.mem 63=i:=by simpa [a,d,e,NatState.put] using st.pos
  have four:BEval R (.set 53 (reg 63)) e 1 t:=assign _ ⟨Or.inl (by decide),e63 ▸ hi⟩ e63
  have ptr (q:NatState) (p:ℕ) (hp:p<R) (rb:q.mem 59=b) (rk:q.mem 38=sp) (ri:q.mem 63=i):
      (spanPtr p).eval q.mem=span b sp i p ∧ (spanPtr p).small R q.mem:=by
    constructor
    · simp [spanPtr,physical,span,cell,Expr.eval,Op.nat,rb,rk,ri]<;>rfl
    · exact ⟨⟨⟨Or.inl (by decide),rb ▸ cfg.base⟩,big⟩,⟨Or.inl (by decide),rk ▸ cfg.dir⟩,
        ⟨big,by change 2<R;omega,Or.inl (by decide),ri ▸ hi⟩,hp⟩
  have hold (j:ℕ) (h1:j≠49) (h2:j≠45) (h3:j≠46) (h4:j≠53):t.mem j=s.mem j:=by simp [t,e,d,a,NatState.put,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h4]
  have stay (j:ℕ) (hj:j<40 ∨ 53<j):t.mem j=s.mem j:=hold _ (by omega) (by omega) (by omega) (by omega)
  have f0:=ptr t 0 (by omega) ((stay 59 (by decide)).trans st.base) ((stay 38 (by decide)).trans st.spanTable) ((stay 63 (by decide)).trans st.pos)
  have t4:t.mem 4=row:=(stay 4 (by decide)).trans st.rows.1
  have h0:128 ≤ span b sp i 0:=high ..
  have h1:128 ≤ span b sp i 1:=high ..
  have five:BEval R (.store (spanPtr 0) (reg 4)) t 1 u:=store f0.2 ⟨Or.inl (by decide),t4 ▸ upto⟩ f0.1 t4 h0
  have us (j:ℕ) (h:j<64):u.mem j=t.mem j:=by simp [u,NatState.put,Function.update_of_ne (by omega : j≠span b sp i 0)]
  have f1:=ptr u 1 (by omega) ((us _ (by decide)).trans ((stay 59 (by decide)).trans st.base)) ((us _ (by decide)).trans ((stay 38 (by decide)).trans st.spanTable))
    ((us _ (by decide)).trans ((stay 63 (by decide)).trans st.pos))
  have ux:u.mem 45=xn:=by rw [us _ (by decide)];simp [t,e,d,NatState.put]
  have uy:u.mem 46=yn:=by rw [us _ (by decide)];simp [t,e,NatState.put]
  have six:BEval R (.store (spanPtr 1) (reg 45*reg 46)) u 1 z:=by
    apply store (v:=reg 45*reg 46) f1.2 ⟨⟨Or.inl (by decide),ux ▸ xf⟩,Or.inl (by decide),uy ▸ yf⟩ f1.1 _ h1
    change u.mem 45*u.mem 46=xn*yn;rw [ux,uy]
  have zs (j:ℕ) (ne:j≠span b sp i 1):z.mem j=u.mem j:=by change (u.put _ _).mem j=_;simp [NatState.put,Function.update_of_ne ne]
  have low (j:ℕ) (hj:j<64):z.mem j=t.mem j:=(zs _ (by omega)).trans (us _ hj)
  refine ⟨.seq one (.seq two (.seq three (.seq four (.seq five (.seq six (.skip _)))))),?_,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · rw [low _ (by decide)];simp [t,e,d,a,NatState.put]
  · rw [low _ (by decide)];simp [t,e,d,NatState.put]
  · rw [low _ (by decide)];simp [t,e,NatState.put]
  · rw [low _ (by decide)];simp [t,NatState.put]
  · rw [zs _ (by simp [span,cell,Nat.pair_eq_pair])];simp [u,NatState.put]
  · change (u.put _ _).mem _=_;simp [NatState.put]
  · intro j a1 a2 a3 a4 a5 a6;rw [zs _ a6];simpa [u,NatState.put,Function.update_of_ne a5] using hold j a1 a2 a3 a4
private theorem emitOne {b bank o sp dom i σ:ℕ} {A B:ℕ→List ℕ} {s:NatState}
    (cfg:Conf (cap σ) b bank o sp dom A B) (st:State b bank o sp dom i A B s) (inside:i<dom):
    ∃v,BEval (cap σ) emitID s (9*((A i).length*(B i).length)+9) v ∧ State b bank o sp dom (i+1) A B v ∧
      v.input=s.input ∧ v.output=s.output ∧ ∀j,OutsideTables b bank sp j → v.mem j=s.mem j:=by
  let k:=sideBank o i
  let ps:=built A B i
  let n:=ps.length
  let xn:=(A i).length
  let yn:=(B i).length
  let z:=planned s b sp k i xn yn n
  obtain ⟨plan_,z49,z45,z46,z53,headBound,tailBound,zin,zout,frame⟩:=planRun cfg st inside
  have large {j:ℕ} (h:128 ≤ j) (a:j≠span b sp i 0) (c:j≠span b sp i 1):z.mem j=s.mem j:=
    frame j (by omega) (by omega) (by omega) (by omega) a c
  have big0:128 ≤ span b sp i 0:=high ..
  have big1:128 ≤ span b sp i 1:=high ..
  have lowZ (j:ℕ) (h:j<64) (a:j≠49) (c:j≠45) (d:j≠46) (e:j≠53):z.mem j=s.mem j:=
    frame j a c d e (by omega) (by omega)
  have different (t a:ℕ) (ne:t≠sp):z.mem (cell b t a)=s.mem (cell b t a):=by
    apply large (high ..) <;>simp [span,cell,Nat.pair_eq_pair,ne]
  have zdata:Rows b bank z.mem ps:=by
    refine ⟨(lowZ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.rows.1,?_⟩
    intro j h
    simpa only [column,identifier,different bank _ (Ne.symm cfg.sep.1),different (bank+1) _ (Ne.symm cfg.sep.2)] using st.rows.2 j h
  obtain ⟨b0,b1,b2,b3,s0,s1⟩:=cfg.independent i inside
  have src:Sources b k z (A i) (B i):=by
    refine ⟨fun j h=>(different k _ (Ne.symm s0)).trans ?_,fun j h=>(different (k+1) _ (Ne.symm s1)).trans ?_⟩
    · simpa [k,handle,sideBank,axis] using (st.left_ i inside).2 j h
    · simpa [k,handle,sideBank,axis] using (st.right_ i inside).2 j h
  have ke:=cfg.axesFit i inside
  have total:=cfg.total
  have room:n+xn*yn<cap σ:=by simpa only [lenStep] using (monotone A B (Nat.succ_le_of_lt inside)).trans_lt total
  have zb:z.mem 59=b:=(lowZ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.base
  have zk:z.mem 58=bank:=(lowZ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.table
  obtain ⟨t,app,prepared,_,tin,tout,keepT,_⟩:=native_anchor_cartesian_rows ps (A i) (B i) i b bank k σ z zdata src zb zk z49 z45 z46 z53
    ⟨b0,b1,b2,b3⟩ cfg.base cfg.bankFit (by dsimp [k];omega) (inside.trans cfg.domain) (cfg.lengths i inside).1 (cfg.lengths i inside).2
    (cfg.coords i inside).1 (cfg.coords i inside).2 (by change xn*yn<cap σ;omega) room.le
  let v:=t.put 63 (i+1)
  have vr (j:ℕ) (ne:j≠63):v.mem j=t.mem j:=by simp [v,NatState.put,Function.update_of_ne ne]
  have notLow {j:ℕ} (small:j<64):¬Writes b bank n (xn*yn) j:=by
    rintro ⟨q,_,_,one⟩
    have hc (f:ℕ):128 ≤ column b bank f q:=high ..
    have id:128 ≤ identifier b bank q:=high ..
    have h0:=hc 0;have h1:=hc 1;have h7:=hc 7
    rcases one with h|h|h|h <;>omega
  have lowT (j:ℕ) (low:j<64) (ok:j=37 ∨ j=38 ∨ j=39 ∨ j=58 ∨ j=59 ∨ j=63):t.mem j=s.mem j:=
    (keepT j (by omega) (by omega) (by omega) (by omega) (notLow low)).trans (lowZ j low (by omega) (by omega) (by omega) (by omega))
  have raw (j:ℕ) (low:j<63) (ok:j=37 ∨ j=38 ∨ j=39 ∨ j=58 ∨ j=59):v.mem j=s.mem j:=
    (vr j (by omega)).trans (lowT j (by omega) (by omega))
  have dep (table a:ℕ) (ne:table≠bank) (ni:table≠bank+1):v.mem (cell b table a)=z.mem (cell b table a):=by
    have ge:=high b table a
    refine (vr _ (by omega)).trans (keepT _ (by omega) (by omega) (by omega) (by omega) ?_)
    rintro ⟨x,_,_,p⟩;simp [column,identifier,cell,Nat.pair_eq_pair,ne,ni] at p
  have rowEnd:Rows b bank v.mem (built A B (i+1)):=by
    rw [plusOne]
    refine ⟨(vr 4 (by decide)).trans prepared.1,?_⟩
    intro j h
    have big (a:ℕ) (ge:128 ≤ a):v.mem a=t.mem a:=vr a (by omega)
    have hc (f:ℕ):128 ≤ column b bank f j:=high ..
    have hd:128 ≤ identifier b bank j:=high ..
    simpa only [big _ (hc _),big _ hd] using prepared.2 j h
  have vside (j a:ℕ) (hj:j<dom) (f:ℕ) (zero:f=0 ∨ f=1):v.mem (cell b (handle o j f) a)=s.mem (cell b (handle o j f) a):=by
    obtain ⟨a0,a1,a2,a3,x0,x1⟩:=cfg.independent j hj
    rcases zero with rfl|rfl
    · simpa [handle,sideBank] using (dep (sideBank o j) a (Ne.symm a0) (Ne.symm a2)).trans (different _ _ (Ne.symm x0))
    · exact (dep (sideBank o j+1) a (Ne.symm a1) (Ne.symm a3)).trans (different _ _ (Ne.symm x1))
  have plist (j:ℕ) (h:j<dom) (f:ℕ) (choice:f=0 ∨ f=1) (xs:List ℕ) (rep:s.mem (countCell b (handle o j f))=xs.length ∧
      ∀x (hx:x<xs.length),s.mem (axis b (handle o j f) x)=xs[x]):
      v.mem (countCell b (handle o j f))=xs.length ∧ ∀x (hx:x<xs.length),v.mem (axis b (handle o j f) x)=xs[x]:=
    ⟨(vside j _ h f choice).trans rep.1,fun x hx=>(vside j _ h f choice).trans (rep.2 x hx)⟩
  have dir:directories b sp v (i+1) A B:=by
    intro j hj
    have eq (a:ℕ):v.mem (span b sp j a)=z.mem (span b sp j a):=dep sp _ cfg.sep.1 cfg.sep.2
    rw [eq,eq]
    by_cases h:j=i
    · subst j;exact ⟨headBound,tailBound⟩
    · have hlt:j < i:=by omega
      have stable (p:ℕ) (hp:p ≤ 1):z.mem (span b sp j p)=s.mem (span b sp j p):=by
        apply large (high ..) <;>simp [span,cell,Nat.pair_eq_pair]<;>omega
      rw [stable _ (by decide),stable _ (by decide)];exact st.spans j hlt
  have c63:t.mem 63=i:=(lowT _ (by decide) (by decide)).trans st.pos
  have inc:BEval (cap σ) (incr 63) t 1 v:=by
    change BEval _ (.set 63 (reg 63+1)) _ _ (t.put 63 (i+1));rw [←c63]
    exact .set ⟨⟨Or.inl (by decide),c63 ▸ inside.trans cfg.domain⟩,by have:=cfg.large;change 1<cap σ;omega⟩
  refine ⟨v,?_,⟨(raw _ (by decide) (by decide)).trans st.base,(raw _ (by decide) (by decide)).trans st.table,
    (raw _ (by decide) (by decide)).trans st.orig,(raw _ (by decide) (by decide)).trans st.spanTable,
    (raw _ (by decide) (by decide)).trans st.total,by simp [v,NatState.put],
    fun j h=>plist j h 0 (Or.inl rfl) _ (st.left_ j h),fun j h=>plist j h 1 (Or.inr rfl) _ (st.right_ j h),rowEnd,dir⟩,
    tin.trans zin,tout.trans zout,?_⟩
  · rw [show 9*((A i).length*(B i).length)+9=6+(9*((A i).length*(B i).length)+2+(1+0)) by omega]
    exact .seq plan_ (.seq app (.seq inc (.skip _)))
  · intro j h
    have ge:=h.1
    have away:¬Writes b bank n (xn*yn) j:=by
      rintro ⟨q,_,_,a|a|a|a⟩ <;>first | exact (h.2 _).1 a | exact (h.2 _).2.1 a
    exact (vr _ (by omega)).trans ((keepT _ (by omega) (by omega) (by omega) (by omega) away).trans
      (large ge (h.2 _).2.2 (h.2 _).2.2))
private theorem buildRange {b bank o sp dom σ:ℕ} {A B:ℕ→List ℕ} (cfg:Conf (cap σ) b bank o sp dom A B)
    (len i:ℕ) (s:NatState) (last:i+len=dom) (st:State b bank o sp dom i A B s):
    ∃n v,BEval (cap σ) (.whileLt (reg 63) (reg 39) emitID) s n v ∧
      n+9*(built A B i).length ≤ 1+10*len+9*(built A B dom).length ∧ State b bank o sp dom dom A B v ∧
      v.input=s.input ∧ v.output=s.output ∧ ∀j,OutsideTables b bank sp j → v.mem j=s.mem j:=by
  induction len generalizing i s with
  | zero=>
    have eq:i=dom:=by simpa using last
    subst i
    have test:(reg 63).small (cap σ) s.mem ∧ (reg 39).small (cap σ) s.mem:=
      ⟨⟨Or.inl (by decide),st.pos ▸ cfg.domain⟩,Or.inl (by decide),st.total ▸ cfg.domain⟩
    exact ⟨1,s,.stop test (by change s.mem 39 ≤ s.mem 63;rw [st.pos,st.total]),by simp,st,rfl,rfl,by simp⟩
  | succ len ih=>
    have hi:i<dom:=by omega
    obtain ⟨t,run_,next,inp,out,frame⟩:=emitOne cfg st hi
    obtain ⟨n,v,tail,nt,done_,vi,vo,away⟩:=ih (i+1) t (by omega) next
    have test:(reg 63).small (cap σ) s.mem ∧ (reg 39).small (cap σ) s.mem:=
      ⟨⟨Or.inl (by decide),st.pos ▸ hi.trans cfg.domain⟩,Or.inl (by decide),st.total ▸ cfg.domain⟩
    refine ⟨_,v,.more test (by change s.mem 63<s.mem 39;rw [st.pos,st.total];exact hi) run_ tail,?_,done_,vi.trans inp,vo.trans out,fun j h=>(away _ h).trans (frame _ h)⟩
    rw [lenStep] at nt;omega
theorem solution (A B:ℕ→List ℕ) (b bank origin dir dom σ:ℕ) (s:NatState)
    (base:b<cap σ) (bankFit:bank<cap σ) (org:origin<cap σ) (spanFit:dir<cap σ) (domain:dom<cap σ)
    (separate:dir≠bank ∧ dir≠bank+1)
    (independent:∀ i < dom,let k:=origin+2*i
      bank≠k ∧ bank≠k+1 ∧ bank+1≠k ∧ bank+1≠k+1 ∧ dir≠k ∧ dir≠k+1)
    (axes:∀ i < dom,origin+2*i+1<cap σ) (lengths:∀ i < dom,(A i).length<cap σ ∧ (B i).length<cap σ)
    (coords:∀ i < dom,(∀x∈A i,x<cap σ) ∧ (∀y∈B i,y<cap σ)) (total:(TerminalPairs.points (List.range dom) A B).length<cap σ)
    (rb:s.mem 59=b) (rk:s.mem 58=bank) (ro:s.mem 37=origin) (rs:s.mem 38=dir) (rd:s.mem 39=dom) (empty:s.mem 4=0)
    (left_:prefixLists b origin 0 dom s A) (right_:prefixLists b origin 1 dom s B):
    let pts:=TerminalPairs.points (List.range dom) A B
    ∃n v,BEval (cap σ) assemble s n v ∧ n ≤ 2+10*dom+9*pts.length ∧ Rows b bank v.mem pts ∧
      directories b dir v dom A B ∧ v.mem 63=dom ∧ v.mem 58=bank ∧ v.mem 59=b ∧ v.input=s.input ∧ v.output=s.output ∧
      (∀j,128 ≤ j → (∀a,j≠cell b bank a ∧ j≠cell b (bank+1) a ∧ j≠cell b dir a) → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(assemble.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (assemble.emit.code pc) → Matches s (view st) →
        ∃ j,j ≤ (assemble.emit.size+2)*n ∧ (run P ω st j).pc=pc+assemble.emit.size ∧ Matches v (view (run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  intro pts
  let z:=s.put 63 0
  have large:128<cap σ:=by unfold cap;have le:=Nat.pow_le_pow_left (by omega : 3 ≤ σ+3) 8;omega
  have cfg:Conf (cap σ) b bank origin dir dom A B:=⟨large,base,bankFit,org,spanFit,domain,separate,independent,axes,lengths,coords,total⟩
  have stable (j:ℕ) (ne:j≠63):z.mem j=s.mem j:=by simp [z,NatState.put,Function.update_of_ne ne]
  have orig (k a:ℕ):z.mem (cell b k a)=s.mem (cell b k a):=stable _ (by have:=high b k a;omega)
  have carry (side:ℕ) (C:ℕ→List ℕ) (rep:prefixLists b origin side dom s C):prefixLists b origin side dom z C:=by
    intro i hi;exact ⟨(orig ..).trans (rep i hi).1,fun j h=>(orig ..).trans ((rep i hi).2 j h)⟩
  have init:State b bank origin dir dom 0 A B z:=⟨(stable _ (by decide)).trans rb,(stable _ (by decide)).trans rk,(stable _ (by decide)).trans ro,
    (stable _ (by decide)).trans rs,(stable _ (by decide)).trans rd,by simp [z,NatState.put],carry 0 A left_,carry 1 B right_,
    ⟨(stable _ (by decide)).trans empty,by simp [built,TerminalPairs.points]⟩,by simp [directories]⟩
  obtain ⟨n,v,run_,nt,done_,inp,out,frame⟩:=buildRange cfg dom 0 z (by omega) init
  have trace:BEval (cap σ) assemble s (1+n) v:=.seq (.set (by change 0<cap σ;omega)) run_
  refine ⟨_,v,trace,?_,done_.rows,done_.spans,done_.pos,done_.table,done_.base,inp,out,
    fun j h g=>(frame _ ⟨h,g⟩).trans (stable _ (by omega)),?_⟩
  · change 1+n ≤ 2+10*dom+9*(built A B dom).length;omega
  · intro w pc st P ω wide entry code start
    have room:assemble.room:=by repeat' first | apply And.intro | exact True.intro | decide
    obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ room σ w wide s v _ trace P ω pc st entry code start
    exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
