-- Prove2me | solution 1 for DynApproxIdx.Main.native_anchor_cartesian_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:30:36.713745+00:00
-- url     : https://prove2.me/submissions/078f275b-fe83-410e-8db8-fd1bc171e6b3

import Definitions.hex_fa.hex_46.Def_DynApproxIdx_Main_AnchorCartesianRows
import Definitions.hex_75.hex_ab.Def_DynApproxIdx_Main_AnchorPlaneRows
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.AnchorPlaneRows
open RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.AnchorCartesianRows
set_option maxRecDepth 8192
private theorem high (b k a:ℕ):128 ≤ cell b k a:=by unfold cell;omega
set_option maxHeartbeats 1500000
private theorem highCol (b k f i:ℕ) : 128 ≤ column b k f i:=by unfold column cell;omega
private theorem highId (b k i:ℕ) : 128 ≤ identifier b k i:=by unfold identifier cell;omega
@[simp] private theorem colEq {b k f g i j:ℕ}:column b k f i=column b k g j ↔ f=g ∧ i=j:=by simp [column,cell,addr,Nat.pair_eq_pair]
@[simp] private theorem idEq {b k i j:ℕ}:identifier b k i=identifier b k j ↔ i=j:=by simp [identifier,cell,Nat.pair_eq_pair]
@[simp] private theorem idCol {b k i f j:ℕ}:identifier b k i≠column b k f j:=by simp [identifier,column,cell,Nat.pair_eq_pair]
@[simp] private theorem colId {b k i f j:ℕ}:column b k f j≠identifier b k i:=Ne.symm idCol
private theorem store (R:ℕ) {s:NatState} (p e:Expr) (i x:ℕ) (ps:p.small R s.mem) (ext:128 ≤ i)
    (vs:e.small R s.mem) (ep:p.eval s.mem=i) (ex:e.eval s.mem=x):
    BEval R (.store p e) s 1 (s.put i x):=by
  rw [←ep,←ex];exact .store ps (Or.inr (ep ▸ ext)) vs
private def Args (s:NatState) (b bank i x y id:ℕ) := s.mem 59=b ∧ s.mem 58=bank ∧ s.mem 4=i ∧
  s.mem 51=x ∧ s.mem 52=y ∧ s.mem 53=id
private theorem putArgs (s:NatState) {b bank i x y id p:ℕ} (a:Args s b bank i x y id) (v:ℕ) (high:128 ≤ p):
    Args (s.put p v) b bank i x y id:=by
  have ne {j:ℕ} (h:j<64):j≠p:=by omega
  simpa only [Args,NatState.put,Function.update_of_ne (ne (by decide : 59<64)),Function.update_of_ne (ne (by decide : 58<64)),
    Function.update_of_ne (ne (by decide : 4<64)),Function.update_of_ne (ne (by decide : 51<64)),
    Function.update_of_ne (ne (by decide : 52<64)),Function.update_of_ne (ne (by decide : 53<64))] using a
private theorem rowRun {R b bank i x y id:ℕ} {s:NatState} (h:Args s b bank i x y id)
    (rb:b<R) (rk:bank<R) (ri:i<R) (rx:x<R) (ry:y<R) (rd:id<R) (hr:128<R):
    BEval R writeRow s 5 (install s b bank i x y id):=by
  let c0:=column b bank 0 i;let c1:=column b bank 1 i;let c7:=column b bank 7 i
  let p:=identifier b bank i
  let a:=s.put c0 x;let u:=a.put c1 y;let v:=u.put c7 i;let z:=v.put p id
  have aa:Args a b bank i x y id:=putArgs s h x (highCol b bank 0 i)
  have au:Args u b bank i x y id:=putArgs a aa y (highCol b bank 1 i)
  have av:Args v b bank i x y id:=putArgs u au i (highCol b bank 7 i)
  have az:Args z b bank i x y id:=putArgs v av id (highId b bank i)
  have col (q:NatState) (args:Args q b bank i x y id) (f:ℕ) (hf:f<R) :
      let E:=target false (address (.lit f) 0 0 (reg 4))
      E.small R q.mem ∧ E.eval q.mem=column b bank f i:=by
    obtain ⟨hb,hk,hi,hx,hy,hd⟩:=args
    simp [target,index,address,column,cell,addr,Expr.small,Expr.eval,Op.nat,Outside,hb,hk,hi,rb,rk,ri,hr,hf]
    all_goals omega
  have ptr:
      (target true (128+reg 4)).small R v.mem ∧ (target true (128+reg 4)).eval v.mem=p:=by
    obtain ⟨hb,hk,hi,_,_,_⟩:=av
    simp [target,index,p,identifier,cell,Expr.small,Expr.eval,Op.nat,Outside,hb,hk,hi,rb,rk,ri,hr];omega
  have setreg : BEval R (incr 4) z 1 (z.put 4 (i+1)):=by
    change BEval _ (.set 4 (reg 4+1)) _ _ _;rw [←az.2.2.1]
    exact .set ⟨⟨Or.inl (by decide),az.2.2.1 ▸ ri⟩,by change 1<R; omega⟩
  have A:=col s h 0 (by omega);have B:=col a aa 1 (by omega);have C:=col u au 7 (by omega)
  let E (f:ℕ):=target false (address (.lit f) 0 0 (reg 4))
  have s0:BEval R (.store (E 0) (reg 51)) s 1 a:=
    store R (E 0) (reg 51) c0 x A.1 (highCol b bank 0 i) ⟨Or.inl (by decide),h.2.2.2.1 ▸ rx⟩ A.2 h.2.2.2.1
  have s1:BEval R (.store (E 1) (reg 52)) a 1 u:=
    store R (E 1) (reg 52) c1 y B.1 (highCol b bank 1 i) ⟨Or.inl (by decide),aa.2.2.2.2.1 ▸ ry⟩ B.2 aa.2.2.2.2.1
  have s7:BEval R (.store (E 7) (reg 4)) u 1 v:=
    store R (E 7) (reg 4) c7 i C.1 (highCol b bank 7 i) ⟨Or.inl (by decide),au.2.2.1 ▸ ri⟩ C.2 au.2.2.1
  have sid:BEval R (.store (target true (128+reg 4)) (reg 53)) v 1 z:=
    store R _ (reg 53) p id ptr.1 (highId b bank i) ⟨Or.inl (by decide),av.2.2.2.2.2 ▸ rd⟩ ptr.2 av.2.2.2.2.2
  exact .seq s0 (.seq s1 (.seq s7 (.seq sid (.seq setreg (.skip _)))))
private theorem rowAppended {b k x y id:ℕ} {s:NatState} {pts:Points} (h:Rows b k s.mem pts):
    Rows b k (install s b k pts.length x y id).mem (pts++[(x,y,id)]) :=by
  let n:=pts.length
  have ne (f j:ℕ) : column b k f j≠4:=by have:=highCol b k f j;omega
  have val (j:ℕ) : identifier b k j≠4:=by have:=highId b k j;omega
  constructor
  · simp [install,NatState.put]
  · intro j hj
    by_cases before:j<pts.length
    · have eq:point (pts++[(x,y,id)]) j=point pts j:=by simp [point,List.getElem?_append_left before]
      obtain ⟨u,v,z,a⟩:=h.2 j before
      simp [install,NatState.put,Function.update_of_ne,ne,val,eq,show j≠pts.length by omega,u,v,z,a]
    · have eq:j=pts.length:=by simp at hj;omega
      subst j
      simp [install,NatState.put,Function.update_of_ne,ne,val,point]

@[simp] private theorem sizeBatch (xs ys:List ℕ) (id:ℕ):(batch xs ys id).length=xs.length*ys.length:=by
  induction xs with
  | nil=>simp [batch]
  | cons x xs ih=>simpa [batch,Nat.succ_mul,Nat.add_comm] using congrArg (ys.length+·) ih
private theorem atBatch (xs ys:List ℕ) (id j:ℕ) (h:j<xs.length*ys.length) :
    ∃ (il:j/ys.length<xs.length) (ir:j%ys.length<ys.length),
      (batch xs ys id)[j]?=some (xs[j/ys.length],ys[j%ys.length],id):=by
  have yp:0<ys.length:=by by_contra! hz;simp [show ys.length=0 by omega] at h
  have il:= (Nat.div_lt_iff_lt_mul yp).2 h
  have ir:=Nat.mod_lt j yp
  refine ⟨il,ir,?_⟩
  induction xs generalizing j with
  | nil=>simp at h
  | cons x xs ih=>
    change ((ys.map fun y=>(x,y,id))++batch xs ys id)[j]?=_
    by_cases small:j<ys.length
    · rw [List.getElem?_append_left (by simpa using small)]
      simp [List.getElem?_map,List.getElem?_eq_getElem small,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]
    · have h':j-ys.length<xs.length*ys.length:=by simp [Nat.succ_mul] at h;omega
      have eq:j=(j-ys.length)+ys.length:=by omega
      have div:j/ys.length=(j-ys.length)/ys.length+1:=by conv_lhs=>rw [eq]; exact Nat.add_div_right _ yp
      have rem:j%ys.length=(j-ys.length)%ys.length:=by conv_lhs=>rw [eq]; exact Nat.add_mod_right ..
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt small)]
      simp only [List.length_map]
      have entry:=ih (j-ys.length) h' ((Nat.div_lt_iff_lt_mul yp).2 h') (Nat.mod_lt _ yp)
      simpa only [div,rem,List.getElem_cons_succ] using entry
private structure Source (b bank axes:ℕ) (xs ys:List ℕ) (id r:ℕ) (s:NatState) : Prop where
  rb:s.mem 59=b
  rk:s.mem 58=bank
  ra:s.mem 49=axes
  xcount:s.mem 45=xs.length
  ycount:s.mem 46=ys.length
  which:s.mem 53=id
  cursor:s.mem 47=r
  sources:Sources b axes s xs ys
private def Prohibited (j:ℕ):=j=4 ∨ j=47 ∨ j=51 ∨ j=52
private def Separate (bank axes:ℕ):=bank≠axes ∧ bank≠axes+1 ∧ bank+1≠axes ∧ bank+1≠axes+1
private structure Fit (R b bank axes id:ℕ) (xs ys:List ℕ) : Prop where
  base:b<R
  table:bank<R
  axesBound:axes<R
  idBound:id<R
  xBound:xs.length<R
  yBound:ys.length<R
  capHigh:128<R
  allX:∀x∈xs,x<R
  allY:∀y∈ys,y<R
private theorem oneRow {R b bank axes id r:ℕ} {xs ys:List ℕ} {pts:Points} {s:NatState}
    (env:Source b bank axes xs ys id r s) (fit:Fit R b bank axes id xs ys) (dis:Separate bank axes)
    (room:pts.length<R) (live:r<xs.length*ys.length) (counter:r<R) (rows:Rows b bank s.mem pts) :
    ∃ (t:NatState) (p:TerminalPairs.Point),BEval R AnchorCartesianRows.step s 8 t ∧ (batch xs ys id)[r]?=some p ∧
      Rows b bank t.mem (pts++[p]) ∧ Source b bank axes xs ys id (r+1) t ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j,¬Prohibited j → ¬Writes b bank pts.length 1 j → t.mem j=s.mem j:=by
  obtain ⟨il,ir,entry⟩:=atBatch xs ys id r live
  let i:=r/ys.length
  let j:=r%ys.length
  let x:=xs[i]
  let y:=ys[j]
  let A:=axisAddress false (reg 47/reg 46)
  let B:=axisAddress true (reg 47%reg 46)
  let u:=s.put 51 x
  let v:=u.put 52 y
  let z:=install v b bank pts.length x y id
  let t:=z.put 47 (r+1)
  have quotient:(reg 47/reg 46:Expr).eval s.mem=r/ys.length:=by change s.mem 47 / s.mem 46=_;rw [env.cursor,env.ycount]
  have readX:s.mem (A.eval s.mem)=x:=by simpa [A,axisAddress,axis,cell,Expr.eval,Op.nat,env.rb,env.ra,env.cursor,env.ycount,i,quotient] using env.sources.1 i il
  have keepU (q:ℕ) (h:q≠51):u.mem q=s.mem q:=by simp [u,NatState.put,Function.update_of_ne h]
  have keepV (q:ℕ) (a:q≠51) (b:q≠52):v.mem q=s.mem q:=by simp [v,u,NatState.put,Function.update_of_ne b,Function.update_of_ne a]
  have evalB:B.eval u.mem=axis b (axes+1) j:=by simp [B,axisAddress,axis,cell,Expr.eval,Op.nat,keepU _ (by decide : 59≠51),keepU _ (by decide : 49≠51),
    keepU _ (by decide : 47≠51),keepU _ (by decide : 46≠51),env.rb,env.ra,env.cursor,env.ycount,j]<;>rfl
  have readY:u.mem (B.eval u.mem)=y:=by rw [evalB,keepU];exact env.sources.2 j ir;have:=high b (axes+1) (128+j);unfold axis;omega
  have smA:A.small R s.mem:=⟨⟨⟨Or.inl (by decide),env.rb ▸ fit.base⟩,fit.capHigh⟩,⟨⟨Or.inl (by decide),env.ra ▸ fit.axesBound⟩,fit.capHigh,
    ⟨Or.inl (by decide),env.cursor ▸ counter⟩,Or.inl (by decide),env.ycount ▸ fit.yBound⟩⟩
  have su (q:ℕ) (hq:q<64) (ne:q≠51) (val:s.mem q<R):(reg q).small R u.mem:=⟨Or.inl hq,(keepU _ ne) ▸ val⟩
  have smB:B.small R u.mem:=⟨⟨su 59 (by decide) (by decide) (env.rb ▸ fit.base),fit.capHigh⟩,
    ⟨⟨su 49 (by decide) (by decide) (env.ra ▸ fit.axesBound),by have:=fit.capHigh;change 1<R;omega⟩,fit.capHigh,
    su 47 (by decide) (by decide) (env.cursor ▸ counter),su 46 (by decide) (by decide) (env.ycount ▸ fit.yBound)⟩⟩
  have evA:A.eval s.mem=axis b axes i:=by simp [A,axisAddress,axis,cell,Expr.eval,Op.nat,env.rb,env.ra,env.cursor,env.ycount,i,quotient]
  have xf:=fit.allX x (List.getElem_mem il)
  have yf:=fit.allY y (List.getElem_mem ir)
  have wx:BEval R (.set 51 (.load A)) s 1 u:=by
    change BEval _ _ _ _ (s.put 51 x);rw [←readX];exact .set ⟨smA,Or.inr (evA ▸ high ..),readX ▸ xf⟩
  have wy:BEval R (.set 52 (.load B)) u 1 v:=by
    change BEval _ _ _ _ (u.put 52 y);rw [←readY];exact .set ⟨smB,Or.inr (evalB ▸ high ..),readY ▸ yf⟩
  have vr:Rows b bank v.mem pts:=by
    refine ⟨(keepV _ (by decide) (by decide)).trans rows.1,?_⟩
    intro q h
    have low (a:ℕ) (ha:128  ≤  a):v.mem a=s.mem a:=keepV a (by omega) (by omega)
    simpa only [low _ (highCol ..),low _ (highId ..)] using rows.2 q h
  have args:Args v b bank pts.length x y id:=⟨(keepV _ (by decide) (by decide)).trans env.rb,(keepV _ (by decide) (by decide)).trans env.rk,
    vr.1,by simp [v,u,NatState.put],by simp [v,NatState.put],(keepV _ (by decide) (by decide)).trans env.which⟩
  have tr:=rowRun args fit.base fit.table room xf yf fit.idBound fit.capHigh
  have zr:=rowAppended (x:=x) (y:=y) (id:=id) vr
  have preserve (q:ℕ) (n4:q≠4) (nc:∀f,q≠column b bank f pts.length) (ni:q≠identifier b bank pts.length):
      z.mem q=v.mem q:=by simp [z,install,NatState.put,Function.update_of_ne n4,Function.update_of_ne ni,Function.update_of_ne (nc 7),Function.update_of_ne (nc 1),Function.update_of_ne (nc 0)]
  have lowZ (q:ℕ) (h:q<64) (h4:q≠4) (h51:q≠51) (h52:q≠52):z.mem q=s.mem q:=
    (preserve q h4 (fun f=>by have:=highCol b bank f pts.length;omega) (by have:=highId b bank pts.length;omega)).trans (keepV q h51 h52)
  have c47:z.mem 47=r:=(lowZ _ (by decide) (by decide) (by decide) (by decide)).trans env.cursor
  have inc:BEval R (incr 47) z 1 t:=by
    change BEval _ (.set 47 (reg 47+1)) _ _ (z.put 47 (r+1));rw [←c47]
    exact .set ⟨⟨Or.inl (by decide),c47 ▸ counter⟩,by have:=fit.capHigh;change 1<R;omega⟩
  have keepT (q:ℕ) (h:q≠47):t.mem q=z.mem q:=by simp [t,NatState.put,Function.update_of_ne h]
  have below (q:ℕ) (h:q<64) (h4:q≠4) (h47:q≠47) (h51:q≠51) (h52:q≠52):t.mem q=s.mem q:=(keepT q h47).trans (lowZ q h h4 h51 h52)
  have other (q:ℕ) (n:¬Prohibited q) (w:¬Writes b bank pts.length 1 q):t.mem q=s.mem q:=by
    simp only [Prohibited,not_or] at n
    have miss: q≠column b bank 0 pts.length ∧ q≠column b bank 1 pts.length ∧ q≠column b bank 7 pts.length ∧ q≠identifier b bank pts.length:=by
      exact by simpa [Writes,not_or] using (show ¬(q=column b bank 0 pts.length ∨ q=column b bank 1 pts.length ∨ q=column b bank 7 pts.length ∨ q=identifier b bank pts.length) from fun e=>w ⟨pts.length,le_rfl,by omega,e⟩)
    simp only [t,z,v,u,install,NatState.put,Function.update_of_ne n.1,Function.update_of_ne n.2.1,Function.update_of_ne n.2.2.1,
      Function.update_of_ne n.2.2.2,Function.update_of_ne miss.1,Function.update_of_ne miss.2.1,Function.update_of_ne miss.2.2.1,Function.update_of_ne miss.2.2.2]
  have bystander (a q:ℕ) (ne:bank≠a) (ne':bank+1≠a):t.mem (axis b a q)=s.mem (axis b a q):=by
    have ge:=high b a (128+q)
    apply other
    · unfold Prohibited axis;omega
    · rintro ⟨i,_,_,one⟩
      simp [axis,column,identifier,cell,Nat.pair_eq_pair,Ne.symm ne,Ne.symm ne'] at one
  refine ⟨t,(x,y,id),.seq wx (.seq wy (.seq tr (.seq inc (.skip _)))),entry,?_,?_,rfl,rfl,other⟩
  · refine ⟨(keepT 4 (by decide)).trans zr.1,?_⟩
    intro q h
    have big (a:ℕ) (ge:128  ≤  a):t.mem a=z.mem a:=keepT a (by omega)
    simpa only [big _ (highCol ..),big _ (highId ..)] using zr.2 q h
  · refine ⟨(below _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans env.rb,
      (below _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans env.rk,
      (below _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans env.ra,
      (below _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans env.xcount,
      (below _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans env.ycount,
      (below _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans env.which,by simp [t,NatState.put],?_,?_⟩
    · intro q h;exact (bystander axes q dis.1 dis.2.2.1).trans (env.sources.1 q h)
    · intro q h;exact (bystander (axes+1) q dis.2.1 dis.2.2.2).trans (env.sources.2 q h)
private theorem loopRun {R b bank axes id:ℕ} (xs ys:List ℕ) (todo:List TerminalPairs.Point)
    (fit:Fit R b bank axes id xs ys) (dis:Separate bank axes) (total:xs.length*ys.length<R)
    (r:ℕ) (pts:Points) (s:NatState) (env:Source b bank axes xs ys id r s) (range:r ≤ xs.length*ys.length)
    (remains:(batch xs ys id).drop r=todo) (room:pts.length+todo.length ≤ R) (rows:Rows b bank s.mem pts) :
    ∃t,BEval R AnchorCartesianRows.loop s (9*todo.length+1) t ∧ Rows b bank t.mem (pts++todo) ∧
      Source b bank axes xs ys id (xs.length*ys.length) t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀j,¬Prohibited j → ¬Writes b bank pts.length todo.length j → t.mem j=s.mem j:=by
  induction todo generalizing r pts s with
  | nil=>
    have empty:=congrArg List.length remains
    simp only [List.length_drop,sizeBatch,List.length_nil] at empty
    have eq:r=xs.length*ys.length:=by omega
    have test:(reg 47).small R s.mem ∧ (reg 45*reg 46:Expr).small R s.mem:=
      ⟨⟨Or.inl (by decide),env.cursor ▸ (by omega)⟩,⟨Or.inl (by decide),env.xcount ▸ fit.xBound⟩,Or.inl (by decide),env.ycount ▸ fit.yBound⟩
    refine ⟨s,.stop test (by change s.mem 45*s.mem 46 ≤ s.mem 47;rw [env.xcount,env.ycount,env.cursor,eq]),by simpa using rows,eq ▸ env,rfl,rfl,by simp⟩
  | cons p tail ih=>
    have sz:=congrArg List.length remains
    simp only [List.length_drop,sizeBatch,List.length_cons] at sz
    have live:r<xs.length*ys.length:=by omega
    have enough:pts.length<R:=by simp at room;omega
    obtain ⟨u,q,first,got,more,ctx,ui,uo,away⟩:=oneRow env fit dis enough live (by omega) rows
    have at0:=congrArg (fun xs:List TerminalPairs.Point=>xs[0]?) remains
    simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at at0
    have eq:q=p:=by simpa [got] using at0
    subst q
    have tailEq:(batch xs ys id).drop (r+1)=tail:=by
      have z:=congrArg (List.drop 1) remains
      simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero,Nat.add_comm 1] using z
    have space:(pts++[p]).length+tail.length ≤ R:=by simp at room ⊢;omega
    obtain ⟨v,rest,out,state,vi,vo,frame⟩:=ih (r+1) (pts++[p]) u ctx (by omega) tailEq space more
    have test:(reg 47).small R s.mem ∧ (reg 45*reg 46:Expr).small R s.mem:=
      ⟨⟨Or.inl (by decide),env.cursor ▸ (by omega)⟩,⟨Or.inl (by decide),env.xcount ▸ fit.xBound⟩,Or.inl (by decide),env.ycount ▸ fit.yBound⟩
    have path:=Executes.more test (by change s.mem 47<s.mem 45*s.mem 46;rw [env.cursor,env.xcount,env.ycount];exact live) first rest
    refine ⟨v,by rw [show 9*(p::tail).length+1=1+8+(9*tail.length+1) by simp;omega];exact path,by simpa using out,state,vi.trans ui,vo.trans uo,?_⟩
    intro j allowed clear
    have nohead:¬Writes b bank pts.length 1 j:=by
      rintro ⟨i,l,h,which⟩;apply clear;exact ⟨i,l,by simp;omega,which⟩
    have notail:¬Writes b bank (pts++[p]).length tail.length j:=by
      rintro ⟨i,l,h,which⟩;apply clear;simp at l h;exact ⟨i,by omega,by simp;omega,which⟩
    exact (frame j allowed notail).trans (away j allowed nohead)
theorem solution (pts:Points) (xs ys:List ℕ) (id base bank axes σ:ℕ) (s:NatState)
    (data:Rows base bank s.mem pts) (src:Sources base axes s xs ys)
    (rb:s.mem 59=base) (rk:s.mem 58=bank) (ra:s.mem 49=axes) (xx:s.mem 45=xs.length) (yy:s.mem 46=ys.length) (which:s.mem 53=id)
    (separate:bank≠axes ∧ bank≠axes+1 ∧ bank+1≠axes ∧ bank+1≠axes+1)
    (bb:base<cap σ) (bk:bank<cap σ) (ba:axes<cap σ) (bi:id<cap σ)
    (bx:xs.length<cap σ) (by_:ys.length<cap σ) (ax:∀x∈xs,x<cap σ) (ay:∀y∈ys,y<cap σ)
    (total:xs.length*ys.length<cap σ) (space:pts.length+xs.length*ys.length ≤ cap σ) :
    ∃v,BEval (cap σ) AnchorCartesianRows.append s (9*(xs.length*ys.length)+2) v ∧
      Rows base bank v.mem (pts++TerminalPairs.points [id] (fun _=>xs) (fun _=>ys)) ∧ v.mem 47=xs.length*ys.length ∧
      v.input=s.input ∧ v.output=s.output ∧ (∀j,j≠4 → j≠47 → j≠51 → j≠52 →
        ¬Writes base bank pts.length (xs.length*ys.length) j → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(AnchorCartesianRows.append.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (AnchorCartesianRows.append.emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ (AnchorCartesianRows.append.emit.size+2)*(9*(xs.length*ys.length)+2) ∧
          (run P ω st j).pc=pc+AnchorCartesianRows.append.emit.size ∧ Matches v (view (run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  let z:=s.put 47 0
  have large:128<cap σ:=by unfold cap;have le:=Nat.pow_le_pow_left (by omega : 3 ≤ σ+3) 8;omega
  have stable (j:ℕ) (ne:j≠47):z.mem j=s.mem j:=by simp [z,NatState.put,Function.update_of_ne ne]
  have highZ (q:ℕ) (ge:128 ≤ q):z.mem q=s.mem q:=stable q (by omega)
  have init:Rows base bank z.mem pts:=⟨(stable 4 (by decide)).trans data.1,fun i h=>by
    simpa only [highZ _ (highCol ..),highZ _ (highId ..)] using data.2 i h⟩
  have env:Source base bank axes xs ys id 0 z:=⟨(stable _ (by decide)).trans rb,(stable _ (by decide)).trans rk,
    (stable _ (by decide)).trans ra,(stable _ (by decide)).trans xx,(stable _ (by decide)).trans yy,(stable _ (by decide)).trans which,
    by simp [z,NatState.put],fun i hi=>(highZ _ (high ..)).trans (src.1 i hi),fun i hi=>(highZ _ (high ..)).trans (src.2 i hi)⟩
  obtain ⟨v,path,out,last,inp,output,frame⟩:=loopRun xs ys (batch xs ys id) ⟨bb,bk,ba,bi,bx,by_,large,ax,ay⟩ separate total 0 pts z env (by omega) rfl (by simpa using space) init
  have tr:BEval (cap σ) AnchorCartesianRows.append s (9*(xs.length*ys.length)+2) v:=by
    have one:BEval (cap σ) (.set 47 0) s 1 z:=.set (by change 0<cap σ;omega)
    rw [show 9*(xs.length*ys.length)+2=1+(9*(batch xs ys id).length+1) by rw [sizeBatch];omega];exact .seq one path
  refine ⟨v,tr,by simpa [TerminalPairs.points,batch] using out,last.cursor,inp,output,?_,?_⟩
  · intro j a b c d ne
    exact (frame _ (by simp [Prohibited,a,b,c,d]) (by simpa using ne)).trans (stable _ b)
  · intro w pc st P ω wide entry code start
    have room:AnchorCartesianRows.append.room:=by repeat' first | apply And.intro | exact True.intro | decide
    obtain ⟨k,t,pc',state,inside,peak⟩:=native_command_link _ room σ w wide s v _ tr P ω pc st entry code start
    exact ⟨k,t,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
