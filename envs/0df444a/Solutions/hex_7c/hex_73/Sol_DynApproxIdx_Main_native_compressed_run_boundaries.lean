-- Prove2me | solution 1 for DynApproxIdx.Main.native_compressed_run_boundaries
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:15:33.838391+00:00
-- url     : https://prove2.me/submissions/ba44502e-b916-461c-a325-b3eca1f8e2ad

import Definitions.hex_e6.hex_bb.Def_DynApproxIdx_Main_NativeRunBoundaries
open DynApproxIdx.Main NativeNumericFormation NativeRunBoundaries NumericParsePass SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

private def consRow (x : ℕ) : List Row → List Row
  | [] => [(x,1)]
  | (y,n)::ls => if x=y then (x,n+1)::ls else (x,1)::(y,n)::ls

private theorem built (x : ℕ) (xs : List ℕ) : rows (x::xs)=consRow x (rows xs) := by
  rw [rows];cases h : rows xs with | nil => rfl | cons p ys => cases p;rfl
private theorem rowsHead (x : ℕ) (xs : List ℕ) : ∃n tail,rows (x::xs)=(x,n+1)::tail := by
  rw [built];cases rs : rows xs with
  | nil => exact ⟨0,[],rfl⟩
  | cons p ys =>
    obtain ⟨y,n⟩:=p;by_cases eq : x=y
    · exact ⟨n,ys,by simp [consRow,eq]⟩
    · exact ⟨0,(y,n)::ys,by simp [consRow,eq]⟩

private theorem headSame (e : ℕ) (x : ℕ) (xs : List ℕ) :
    rows (List.replicate (e+1) x++xs)=front e (rows (x::xs)) := by
  obtain ⟨n,tail,eq⟩:=rowsHead x xs
  induction e with
  | zero => simp [eq,front,inc]
  | succ e ih =>
    rw [List.replicate_succ,List.cons_append,built,ih,eq];simp [consRow,front,inc,Nat.add_assoc]

private theorem backCons (e x : ℕ) (a : Row) (rs : List Row) :
    consRow x (back e (a::rs))=back e (consRow x (a::rs)) := by
  obtain ⟨y,n⟩:=a
  cases rs with
  | nil => by_cases h : x=y <;> simp [h,consRow,back,inc];omega
  | cons b bs => by_cases h : x=y <;> simp [h,consRow,back]

private theorem rowsNonempty (xs : List ℕ) (x : ℕ) : rows (xs++[x])≠[] := by
  cases xs with
  | nil => simp [rows]
  | cons h t => obtain ⟨n,tail,eq⟩:=rowsHead h (t++[x]);simp [eq]
private theorem tailSame (e : ℕ) (x : ℕ) (xs : List ℕ) :
    rows (xs++List.replicate (e+1) x)=back e (rows (xs++[x])) := by
  induction xs with
  | nil =>
    have h:=headSame e x [];simpa [rows,back,front,inc] using h
  | cons h t ih =>
    simp only [List.cons_append,built,ih]
    rcases eq : rows (t++[x]) with _|⟨a,bs⟩
    · exact False.elim (rowsNonempty t x eq)
    · exact backCons e h a bs
private theorem noFront (ls : List Row) : front 0 ls=ls := by cases ls with | nil => rfl | cons p r => cases p;simp [front,inc]
private theorem noBack (ls : List Row) : back 0 ls=ls := by
  induction ls with
  | nil => rfl
  | cons p ls ih => cases ls with | nil => cases p;simp [back,inc] | cons a t => exact congrArg (p::·) ih
private theorem headEndpoint (e : Edge) (xs : List ℕ) : rows (full e++xs)=front (extra e) (rows (one e++xs)) := by
  cases e with
  | none => simpa [full,one,extra] using (noFront (rows xs)).symm
  | some p => obtain ⟨x,n⟩:=p;simpa [full,one,extra] using headSame n x xs
private theorem tailEndpoint (e : Edge) (xs : List ℕ) : rows (xs++full e)=back (extra e) (rows (xs++one e)) := by
  cases e with
  | none => simpa [full,one,extra] using (noBack (rows xs)).symm
  | some p => obtain ⟨x,n⟩:=p;simpa [full,one,extra] using tailSame n x xs
private theorem endpoints (a b : Edge) (xs : List ℕ) :
    rows (expanded a b xs)=back (extra b) (front (extra a) (rows (narrow a b xs))) := by
  unfold expanded narrow;rw [tailEndpoint,List.append_assoc,List.append_assoc,headEndpoint]

private theorem frontSize (k : ℕ) (ls : List Row) : (front k ls).length=ls.length := by cases ls <;> rfl
private theorem backSize (k : ℕ) (ls : List Row) : (back k ls).length=ls.length := by
  induction ls with
  | nil => rfl
  | cons p ls ih => cases ls with | nil => rfl | cons a t => exact congrArg (·+1) ih
private theorem lastChange (k : ℕ) (pre : List Row) (x : Row) : back k (pre++[x])=pre++[inc k x] := by
  induction pre with
  | nil => rfl
  | cons p pre ih =>
    simp only [List.cons_append]
    cases pre with | nil => rfl | cons a tl => exact congrArg (p::·) ih
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)

private theorem arrCat {m : ℕ → ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hl : i<(a++b).length := by simp;omega
      rw [h i hl,getElem!_pos (a++b) i hl,getElem!_pos a i hi,List.getElem_append_left hi]
    · intro i hi
      have hl : a.length+i<(a++b).length := by simp;omega
      rw [Nat.add_assoc,h (a.length+i) hl,getElem!_pos (a++b) (a.length+i) hl,getElem!_pos b i hi,List.getElem_append_right (by omega : a.length≤a.length+i)]
      simp
  · rintro ⟨hl,hr⟩ i hi
    rw [List.length_append] at hi
    by_cases small : i<a.length
    · rw [hl _ small,getElem!_pos a i small,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_left small]
    · have good : i-a.length<b.length := by omega
      rw [show p+i=p+a.length+(i-a.length) by omega,hr _ good,getElem!_pos b (i-a.length) good,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_right (by omega)]

private theorem recLen (width : ℕ → ℕ) (x : Item) : (descriptor width x).length=6 := by
  cases x with | keep => rfl | make k => cases k <;> rfl
private theorem recordLen (width : ℕ → ℕ) (xs : List Item) : (records width xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (descriptor width x++records width xs).length=6*(xs.length+1);rw [List.length_append,recLen,ih];omega
private theorem regVal {s : NatState} {R r} (small : r<64) (v : s.mem r<R) : (reg r).small R s.mem := ⟨Or.inl small,v⟩
private theorem cellVal {s : NatState} {R r p} (i : ℕ) (small : r<64) (ptr : s.mem r=p) (big : 128 ≤ p) (ad : p+i<R)
    (v : s.mem (p+i)<R) : (cell r i).small R s.mem := by
  refine ⟨⟨regVal small (by omega),by change i<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+i;omega
  · change s.mem (s.mem r+i)<R;rwa [ptr]
private theorem oneBelow (f : Row → ℕ) {rs : List Row} {r} (mem : r∈rs) : f r≤(rs.map f).sum := by
  induction rs with
  | nil => simp at mem
  | cons p rs ih =>
    rw [List.map_cons,List.sum_cons];rcases List.mem_cons.mp mem with rfl|h;omega
    exact (ih h).trans (by omega)

private theorem paid {w : ℕ→ℕ} (a : Row) (rs : List Row) (mem : a∈rs) (R : ℕ)
    (raw : NativeRunBoundaries.mass w rs<R) (pop : population rs<R) : a.2<R ∧ a.2*w a.1<R :=
  ⟨(oneBelow Prod.snd mem).trans_lt pop,(oneBelow (fun p=>p.2*w p.1) mem).trans_lt raw⟩

private theorem frontGrowing (e : ℕ) (w : ℕ→ℕ) (rs : List Row) :
    population rs≤population (front e rs) ∧ NativeRunBoundaries.mass w rs ≤ NativeRunBoundaries.mass w (front e rs) := by
  cases rs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons a rs => simp [population,NativeRunBoundaries.mass,front,inc,Nat.add_mul]
private theorem backGrowing (e : ℕ) (w : ℕ→ℕ) (rs : List Row) :
    population rs≤population (back e rs) ∧ NativeRunBoundaries.mass w rs ≤ NativeRunBoundaries.mass w (back e rs) := by
  rcases List.eq_nil_or_concat rs with rfl|⟨pre,a,eq⟩
  · exact ⟨le_rfl,le_rfl⟩
  · rw [List.concat_eq_append] at eq
    rw [eq,lastChange];simp [population,NativeRunBoundaries.mass,inc,Nat.add_mul]

private theorem bump {R q id n k w ptr delta} (s : NatState) (pfit : ptr<64) (dfit : delta<64)
    (loc : s.mem ptr=q) (add : s.mem delta=k) (lo : 128 ≤ q) (cap : q+6<R) (nk : k<R) (nw : w<R) (nn : n<R) (ntot : n*w<R)
    (old : wordsAt s.mem q [1,id,n,w,n*w,0]) :
    ∃ d : NatState,BEval R (bumpAt ptr delta) s 2 d ∧ d.input=s.input ∧ d.output=s.output ∧
      wordsAt d.mem q [1,id,n+k,w,(n+k)*w,0] ∧ ∀j,j≠q+2 → j≠q+4 → d.mem j=s.mem j := by
  let v:=s.put (q+2) (n+k)
  let d:=v.put (q+4) ((n+k)*w)
  have vf {i : ℕ} (h : i≠q+2) : v.mem i=s.mem i := by simp [v,NatState.put,Function.update_of_ne h]
  have df {i : ℕ} (h : i≠q+4) : d.mem i=v.mem i := by simp [d,NatState.put,Function.update_of_ne h]
  have vptr:=(vf (by omega : ptr≠q+2)).trans loc
  have vadd:=(vf (by omega : delta≠q+2)).trans add
  have n2 : s.mem (q+2)=n := old 2 (by simp)
  have n3 : s.mem (q+3)=w := old 3 (by simp)
  have n4 : s.mem (q+4)=n*w := old 4 (by simp)
  have v3:=(vf (by omega : q+3≠q+2)).trans n3
  have v4:=(vf (by omega : q+4≠q+2)).trans n4
  have r2:=cellVal (s:=s) (p:=q) (R:=R) 2 pfit loc lo (by omega) (n2.trans_lt nn)
  have r3:=cellVal (s:=v) (p:=q) (R:=R) 3 pfit vptr lo (by omega) (v3.trans_lt nw)
  have r4:=cellVal (s:=v) (p:=q) (R:=R) 4 pfit vptr lo (by omega) (v4.trans_lt ntot)
  have a : BEval R (.store (pointer ptr 2) (cell ptr 2+reg delta)) s 1 v := by
    have act : BEval R (.store (pointer ptr 2) (cell ptr 2+reg delta)) s 1 _ :=
      .store ⟨regVal pfit (by omega),by change 2<R;omega⟩ (Or.inr (by change 128 ≤ s.mem ptr+2;omega)) ⟨r2,regVal dfit (by omega)⟩
    simpa [v,cell,pointer,Expr.eval,Op.nat,loc,add,n2] using act
  have b : BEval R (.store (pointer ptr 4) (cell ptr 4+reg delta*cell ptr 3)) v 1 d := by
    have act : BEval R (.store (pointer ptr 4) (cell ptr 4+reg delta*cell ptr 3)) v 1 _ :=
      .store ⟨regVal pfit (by omega),by change 4<R;omega⟩ (Or.inr (by change 128 ≤ v.mem ptr+4;omega)) ⟨r4,regVal dfit (by omega),r3⟩
    simpa [d,cell,pointer,Expr.eval,Op.nat,vptr,vadd,v4,v3,Nat.add_mul] using act
  refine ⟨d,.seq a b,rfl,rfl,?_,fun j x y => (df y).trans (vf x)⟩
  intro i hi;change i<6 at hi;interval_cases i
  · exact (df (by omega)).trans ((vf (by omega)).trans (old 0 (by simp)))
  · exact (df (by omega)).trans ((vf (by omega)).trans (old 1 (by simp)))
  · exact (df (by omega)).trans (by simp [v,NatState.put])
  · exact (df (by omega)).trans ((vf (by omega)).trans (old 3 (by simp)))
  · simp [d,NatState.put]
  · exact (df (by omega)).trans ((vf (by omega)).trans (old 5 (by simp)))
private theorem blocksLen (w : ℕ→ℕ) (rs : List Row) : (records w (payload rs)).length=6*rs.length := by simp [recordLen,payload]
private theorem blockEnd (w : ℕ→ℕ) (rs : List Row) (a : Row) :
    records w (payload (rs++[a]))=records w (payload rs)++descriptor w (.make (.power a.1 a.2)) := by
  simp [records,payload,List.flatMap_append]
private theorem firstBlock {R q k} (w : ℕ→ℕ) (rs : List Row) (s : NatState) (lo : 128 ≤ q) (cap : q+6*rs.length<R)
    (fit : k<R) (empty : rs=[] → k=0) (widths : ∀ a∈rs,w a.1<R) (raw : NativeRunBoundaries.mass w rs<R) (pop : population rs<R)
    (loc : s.mem 59=q) (delta : s.mem 62=k) (old : wordsAt s.mem q (records w (payload rs))) :
    ∃ (cost : ℕ) (d : NatState),cost≤3 ∧ BEval R fixFirst s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      wordsAt d.mem q (records w (payload (front k rs))) ∧ ∀j,(j<q ∨ q+6*rs.length≤j) → d.mem j=s.mem j := by
  have zr : (0 : Expr).small R s.mem := by change 0<R;omega
  have val:=regVal (s:=s) (R:=R) (by decide : 62<64) (by omega)
  by_cases zero : k=0
  · rw [zero,noFront]
    exact ⟨1,s,by decide,Executes.no (a:=(0 : Expr)) (b:=reg 62) (s:=s) ⟨zr,val⟩ (by change s.mem 62≤0;omega) (.skip _),rfl,rfl,old,fun _ _=>rfl⟩
  · cases rs with
    | nil => exact False.elim (zero (empty rfl))
    | cons a rs =>
      obtain ⟨x,n⟩:=a
      have ⟨head,tail⟩:=arrCat.mp (show wordsAt s.mem q (descriptor w (.make (.power x n))++records w (payload rs)) from old)
      rw [recLen] at tail
      have hm : (x,n)∈(x,n)::rs := by simp
      obtain ⟨size,total⟩:=paid (x,n) _ hm R raw pop
      have wu:=widths _ hm
      obtain ⟨d,act,di,do',fresh,frame⟩:=bump (id:=x) (w:=w x) (n:=n) s (by decide) (by decide) loc delta lo
        (by simp only [List.length_cons] at cap;omega) fit wu size total head
      refine ⟨3,d,by decide,Executes.yes (a:=(0 : Expr)) (b:=reg 62) (s:=s) ⟨zr,val⟩ (by change 0<s.mem 62;omega) act,di,do',?_,?_⟩
      · change wordsAt d.mem q (descriptor w (.make (.power x (n+k)))++records w (payload rs))
        apply arrCat.mpr;rw [recLen];exact ⟨fresh,arrChange tail (fun j hj _ => frame j (by omega) (by omega))⟩
      · intro j range;simp only [List.length_cons] at range;exact frame j (by omega) (by omega)

private theorem lastBlock {R q k} (w : ℕ→ℕ) (rs : List Row) (s : NatState) (lo : 128 ≤ q) (cap : q+6*rs.length<R)
    (fit : k<R) (empty : rs=[] → k=0) (widths : ∀ a∈rs,w a.1<R) (raw : NativeRunBoundaries.mass w rs<R) (pop : population rs<R)
    (end' : s.mem 60=q+6*rs.length) (delta : s.mem 63=k) (old : wordsAt s.mem q (records w (payload rs))) :
    ∃ (cost : ℕ) (d : NatState),cost≤4 ∧ BEval R fixLast s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      wordsAt d.mem q (records w (payload (back k rs))) ∧ ∀j,j≠57 → (j<q ∨ q+6*rs.length≤j) → d.mem j=s.mem j := by
  have zr : (0 : Expr).small R s.mem := by change 0<R;omega
  have val:=regVal (s:=s) (R:=R) (by decide : 63<64) (by omega)
  by_cases zero : k=0
  · rw [zero,noBack]
    exact ⟨1,s,by decide,Executes.no (a:=(0 : Expr)) (b:=reg 63) (s:=s) ⟨zr,val⟩ (by change s.mem 63≤0;omega) (.skip _),rfl,rfl,old,fun _ _ _=>rfl⟩
  · rcases List.eq_nil_or_concat rs with eq|⟨pre,⟨x,n⟩,eq⟩
    · exact False.elim (zero (empty eq))
    rw [List.concat_eq_append] at eq
    rw [eq,blockEnd] at old
    have ⟨leftRows,head⟩:=arrCat.mp old
    rw [blocksLen] at head
    let p:=q+6*pre.length
    let u:=s.put 57 p
    have uf {i : ℕ} (h : i≠57) : u.mem i=s.mem i := by simp [u,NatState.put,Function.update_of_ne h]
    have u57 : u.mem 57=p := by simp [u,NatState.put]
    have cells : q+6*rs.length=p+6 := by simp [eq,p,Nat.mul_add,Nat.add_assoc]
    have pos : 128 ≤ p := by dsimp [p];omega
    have set : BEval R (.set 57 (reg 60-6)) s 1 u := by
      change BEval _ _ _ _ (s.put 57 p);rw [show p=s.mem 60-6 by omega];exact .set ⟨regVal (by decide) (by omega),by change 6<R;omega⟩
    have uh:=arrChange head (m':=u.mem) (fun j hj _ => uf (by omega))
    have hm : (x,n)∈rs := by simp [eq]
    obtain ⟨size,total⟩:=paid (x,n) _ hm R raw pop
    obtain ⟨d,act,di,do',fresh,frame⟩:=bump (id:=x) (w:=w x) (n:=n) u (by decide) (by decide) u57 ((uf (by decide : 63≠57)).trans delta)
      pos (by omega : p+6<R) fit (widths _ hm) size total uh
    refine ⟨4,d,by decide,Executes.yes (a:=(0 : Expr)) (b:=reg 63) (s:=s) ⟨zr,val⟩ (by change 0<s.mem 63;omega) (.seq set act),di,do',?_,?_⟩
    · rw [eq,lastChange,blockEnd];apply arrCat.mpr;rw [blocksLen]
      refine ⟨arrChange leftRows (fun j hj lt => ?_),fresh⟩
      rw [blocksLen] at lt;change j<p at lt
      exact (frame j (by omega) (by omega)).trans (uf (by omega))
    · intro j ne range;exact (frame j (by dsimp [p] at *;omega) (by dsimp [p] at *;omega)).trans (uf ne)

private theorem repair : NativeRunRepairSpec := by
  refine ⟨?_,?_⟩
  · intro R q k j w rs s lo cap kFit jFit empty widths pop raw loc end' x62 x63 old
    have ⟨bp,bm⟩:=backGrowing j w (front k rs)
    have ⟨fp,fm⟩:=frontGrowing k w rs
    obtain ⟨n,u,nt,act,ui,uo,rec,uf⟩:=firstBlock w rs s lo cap kFit (fun h => (empty h).1) widths ((fm.trans bm).trans_lt raw) ((fp.trans bp).trans_lt pop) loc x62 old
    have eq:=frontSize k rs
    have bound (a : Row) (h : a∈front k rs) : w a.1<R := by
      cases rs with
      | nil => simp [front] at h
      | cons x rs =>
        rcases List.mem_cons.mp h with rfl|mem
        · exact widths x (by simp)
        · exact widths a (List.mem_cons_of_mem _ mem)
    have vanish (h : front k rs=[]) : j=0 := by
      rw [h] at eq
      exact (empty (List.length_eq_zero_iff.mp eq.symm)).2
    have cap':q+6*(front k rs).length<R := by rwa [eq]
    obtain ⟨m,d,mt,run,di,do',data,df⟩:=lastBlock w (front k rs) u lo cap' jFit vanish bound (bm.trans_lt raw) (bp.trans_lt pop)
      ((uf 60 (Or.inl (by omega))).trans (by rwa [eq])) ((uf 63 (Or.inl (by omega))).trans x63) rec
    exact ⟨_,d,by omega,.seq act run,di.trans ui,do'.trans uo,data,fun i ne range => (df i ne (by rwa [eq])).trans (uf i range)⟩
  · unfold fix fixFirst fixLast bumpAt;dsimp [cell,pointer,Cmd.room,Expr.need];repeat' apply And.intro <;> decide

theorem solution : NativeRunRepairSpec ∧ ∀ (a b : Edge) (xs : List ℕ),
    rows (expanded a b xs)=back (extra b) (front (extra a) (rows (narrow a b xs))) := by
  exact ⟨repair,endpoints⟩
