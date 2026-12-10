-- Prove2me | solution 1 for DynApproxIdx.Main.native_group_static_errata_buckets
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:34:11.057283+00:00
-- url     : https://prove2.me/submissions/9374a382-5ee2-4e0d-a866-195805b1c004

import Definitions.hex_a4.hex_6b.Def_DynApproxIdx_Main_NativeErrataBuckets
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation ErrataBuckets WeightedGroups NativeErrataBuckets
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setValue {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem writeValue {R dst v : ℕ} {p x : Expr} (s : NatState) (ps : p.small R s.mem) (xs : x.small R s.mem)
    (eq : p.eval s.mem=dst) (xv : x.eval s.mem=v) (lo : 128≤dst) : BEval R (.store p x) s 1 (s.put dst v) := by
  have h : Outside 64 (p.eval s.mem) := by rw [eq];exact Or.inr lo
  rw [←eq,←xv];exact .store ps h xs
private theorem readAt {R a r v : ℕ} (s : NatState) (low : 128≤a) (aR : a < R) (vR : v < R) (rlo : r < 64)
    (addr : s.mem r=a) (read : s.mem a=v) : (.load (reg r) : Expr).small R s.mem := by
  refine ⟨atReg s rlo aR addr,?_,?_⟩
  · change Outside 64 (s.mem r);rw [addr];exact Or.inr low
  · change s.mem (s.mem r)<R;rw [addr,read];exact vR

private theorem scanRun (R a lim key len : ℕ) (s : NatState) (alo : 128≤a) (remaining : a+len≤lim) (lR : lim < R) (kR : key < R)
    (r0 : s.mem 0=a) (r5 : s.mem 5=key) (r6 : s.mem 6=lim)
    (equal : ∀j < len,s.mem (a+j)=key) (diff : a+len < lim → key < s.mem (a+len) ∧ s.mem (a+len)<R) :
    ∃ cost d,cost≤3*len+4 ∧ BEval R scan s cost d ∧ d.mem 0=a+len ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠0 → j≠6 → d.mem j=s.mem j := by
  induction len generalizing a s with
  | zero =>
    simp only [Nat.add_zero] at *
    have rs : (reg 0).small R s.mem ∧ (reg 6).small R s.mem := ⟨atReg s (by decide) (by omega) r0,atReg s (by decide) lR r6⟩
    by_cases next : a < lim
    · obtain ⟨gt,vr⟩:=diff next
      have vals : (reg 5).small R s.mem ∧ (.load (reg 0) : Expr).small R s.mem := ⟨atReg s (by decide) kR r5,readAt s alo (by omega) vr (by decide) r0 rfl⟩
      let d:=s.put 6 a
      have d0 : d.mem 0=a := (keep _ _ _ _ (by decide)).trans r0
      have d6 : d.mem 6=a := by simp [d,NatState.put]
      have takeNext : BEval R advance s 2 d := .yes vals (by change s.mem 5 < s.mem (s.mem 0);rw [r5,r0];exact gt)
        (setValue s rs.1 r0)
      have stop : BEval R scan d 1 d := .stop ⟨atReg d (by decide) (by omega) d0,atReg d (by decide) (by omega) d6⟩
        (by change d.mem 6≤d.mem 0;rw [d6,d0])
      exact ⟨4,d,by omega,.more rs (by change s.mem 0 < s.mem 6;rw [r0,r6];exact next) takeNext stop,
        d0,rfl,rfl,fun j _ h=>keep _ _ _ j h⟩
    · exact ⟨1,s,by omega,.stop rs (by change s.mem 6 ≤ s.mem 0;rw [r0,r6];omega),r0,rfl,rfl,fun _ _ _=>rfl⟩
  | succ len ih =>
    let t:=s.put 0 (a+1)
    have curr : s.mem a=key := by simpa using equal 0 (by omega)
    have aFit : a < R := by omega
    have regs : (reg 0).small R s.mem ∧ (reg 6).small R s.mem := ⟨atReg s (by decide) aFit r0,atReg s (by decide) lR r6⟩
    have vals : (reg 5).small R s.mem ∧ (.load (reg 0) : Expr).small R s.mem := ⟨atReg s (by decide) kR r5,readAt s alo aFit kR (by decide) r0 curr⟩
    have plus : (reg 0+1 : Expr).small R s.mem := ⟨regs.1,by change 1<R;omega⟩
    have tick : BEval R advance s 2 t := .no vals (by change s.mem (s.mem 0) ≤ s.mem 5;rw [r0,r5,curr]) (setValue s plus (by change s.mem 0+1=a+1;rw [r0]))
    have eqLen : a+1+len=a+(len+1) := by omega
    have kept (j : ℕ) (lo : 128≤j) : t.mem j=s.mem j := keep _ _ _ _ (by omega)
    have equal' (j : ℕ) (hj : j < len) : t.mem (a+1+j)=key := by
      rw [kept _ (by omega),show a+1+j=a+(j+1) by omega];exact equal _ (by omega)
    have diff' : a+1+len < lim → key < t.mem (a+1+len) ∧ t.mem (a+1+len)<R := by
      rw [eqLen,kept _ (by omega)];exact diff
    have ta : t.mem 0=a+1 := by simp [t,NatState.put]
    obtain ⟨n,d,nt,run,dr,di,doo,frame⟩:=ih (a+1) t (by omega) (by omega) ta
      ((keep _ _ _ _ (by decide)).trans r5) ((keep _ _ _ _ (by decide)).trans r6) equal' diff'
    refine ⟨1+2+n,d,by omega,.more regs (by change s.mem 0 < s.mem 6;rw [r0,r6];omega) tick run,
      dr.trans eqLen,di,doo,fun j x y=>(frame j x y).trans (keep _ _ _ j x)⟩

private theorem gatherCorrect (tag : Entry→ℕ) (xs : List Entry) (sorted : xs.Pairwise (fun a b=>tag a≤tag b)) :
    tags (weights (gather tag xs))=xs.map tag ∧ Good (weights (gather tag xs)) := by
  induction xs with
  | nil => simp [gather,weights,Good,tags]
  | cons x xs ih =>
    obtain ⟨lower,order⟩:=List.pairwise_cons.mp sorted
    obtain ⟨equal,nonempty,ascend⟩:=ih order
    cases eq : gather tag xs with
    | nil =>
      have xsEmpty : xs=[] := by
        simpa [eq,weights,tags] using equal.symm
      subst xs
      simp [gather,weights,Good,tags]
    | cons b bs =>
      obtain ⟨y,ys⟩:=b
      have eq' : List.replicate ys.length y++tags (weights bs)=xs.map tag := by simpa [eq,weights,tags] using equal
      have good : Good ((y,ys.length)::weights bs) := by
        exact ⟨by simpa [eq,weights] using nonempty,by simpa [eq,weights] using ascend⟩
      have positive := good.1 (y,ys.length) (by simp)
      have least : tag x≤y := by
        have mem : y∈xs.map tag := by
          rw [←eq'];exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by exact Nat.ne_of_gt positive,rfl⟩)
        obtain ⟨u,hu,rfl⟩:=List.mem_map.mp mem
        exact lower u hu
      by_cases same : tag x=y
      · have tail : tags (weights (gather tag (x::xs)))=tag x::(List.replicate ys.length y++tags (weights bs)) := by
          simp [gather,eq,same,weights,tags,List.replicate_succ]
        refine ⟨tail.trans (congrArg (tag x :: ·) eq'),?_⟩
        simp only [gather,eq,same,if_pos,weights,List.map_cons,List.length_cons]
        refine ⟨?_,?_⟩
        · intro z hz;rcases List.mem_cons.mp hz with rfl|hz
          · simp
          · exact good.1 z (List.mem_cons_of_mem _ hz)
        · simpa only [List.pairwise_cons,weights] using good.2
      · have lt : tag x<y := Nat.lt_of_le_of_ne least same
        refine ⟨?_,?_⟩
        · simp [gather,eq,same,weights,tags,← eq']
        · simp only [gather,eq,same,if_false,weights,List.map_cons,List.length_singleton]
          refine ⟨?_,List.pairwise_cons.mpr ⟨?_,good.2⟩⟩
          · intro z hz;rcases List.mem_cons.mp hz with rfl|hz
            · change 0<1;decide
            · exact good.1 z hz
          · intro z hz;rcases List.mem_cons.mp hz with rfl|hz
            · exact lt
            · exact lt.trans ((List.pairwise_cons.mp good.2).1 z hz)

private theorem prepareRun (R a lim k : ℕ) (s : NatState) (aLo : 128≤a) (aR : a<R) (lR : lim<R) (kR : k<R)
    (r0 : s.mem 0=a) (r1 : s.mem 1=lim) (val : s.mem a=k) :
    ∃ d,BEval R setup s 3 d ∧ d.mem 0=a ∧ d.mem 4=a ∧ d.mem 5=k ∧ d.mem 6=lim ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠4 → j≠5 → j≠6 → d.mem j=s.mem j := by
  let u:=s.put 4 a
  let v:=u.put 5 k
  let d:=v.put 6 lim
  have u0 : u.mem 0=a := (keep _ _ _ _ (by decide)).trans r0
  have uv : u.mem a=k := (keep _ _ _ _ (by omega)).trans val
  have v1 : v.mem 1=lim := (keep _ _ _ _ (by decide)).trans ((keep _ _ _ _ (by decide)).trans r1)
  have t0 : BEval R (.set 4 (reg 0)) s 1 u := setValue s (atReg s (by decide) aR r0) r0
  have t1 : BEval R (.set 5 (.load (reg 0))) u 1 v := setValue u (readAt u aLo aR kR (by decide) u0 uv) (by change u.mem (u.mem 0)=k;rw [u0];exact uv)
  have t2 : BEval R (.set 6 (reg 1)) v 1 d := setValue v (atReg v (by decide) lR v1) v1
  refine ⟨d,.seq t0 (.seq t1 (.seq t2 (.skip _))),?_,?_,?_,?_,rfl,rfl,?_⟩
  · exact (keep _ _ _ _ (by decide)).trans ((keep _ _ _ _ (by decide)).trans u0)
  · simp [d,v,u,NatState.put]
  · simp [d,v,NatState.put]
  · simp [d,NatState.put]
  · exact fun j x y z=>(keep _ _ _ _ z).trans ((keep _ _ _ _ y).trans (keep _ _ _ _ x))

private theorem saveRun (R q k a len : ℕ) (s : NatState) (qLo : 128≤q) (qR : q+3<R) (kR : k<R) (aR : a+len<R)
    (rq : s.mem 3=q) (rk : s.mem 5=k) (ra : s.mem 4=a) (rn : s.mem 0=a+len) :
    ∃ d,BEval R save s 4 d ∧ d.mem 3=q+3 ∧ wordsAt d.mem q [k,a,len] ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠3 → (j < q ∨ q+3≤j) → d.mem j=s.mem j := by
  let u:=s.put q k
  let v:=u.put (q+1) a
  let z:=v.put (q+2) len
  let d:=z.put 3 (q+3)
  have u3 : u.mem 3=q := (keep _ _ _ _ (by omega : 3≠q)).trans rq
  have u4 : u.mem 4=a := (keep _ _ _ _ (by omega : 4≠q)).trans ra
  have v3 : v.mem 3=q := (keep _ _ _ _ (by omega : 3≠q+1)).trans u3
  have v4 : v.mem 4=a := (keep _ _ _ _ (by omega : 4≠q+1)).trans u4
  have v0 : v.mem 0=a+len := (keep _ _ _ _ (by omega : 0≠q+1)).trans ((keep _ _ _ _ (by omega : 0≠q)).trans rn)
  have z3 : z.mem 3=q := (keep _ _ _ _ (by omega : 3≠q+2)).trans v3
  have a0 := atReg (R:=R) s (by decide) (by omega) rq
  have a1 := atReg (R:=R) u (by decide) (by omega) u3
  have a2 := atReg (R:=R) v (by decide) (by omega) v3
  have a3 := atReg (R:=R) z (by decide) (by omega) z3
  have t0 : BEval R (.store (reg 3) (reg 5)) s 1 u := writeValue s a0 (atReg s (by decide) kR rk) rq rk qLo
  have t1 : BEval R (.store (reg 3+1) (reg 4)) u 1 v := writeValue u ⟨a1,by change 1<R;omega⟩
    (atReg u (by decide) (by omega) u4) (by change u.mem 3+1=q+1;rw [u3]) u4 (by omega)
  have t2 : BEval R (.store (reg 3+2) (reg 0-reg 4)) v 1 z := writeValue v ⟨a2,by change 2<R;omega⟩
    ⟨atReg v (by decide) aR v0,atReg v (by decide) (by omega) v4⟩
    (by change v.mem 3+2=q+2;rw [v3]) (by change v.mem 0-v.mem 4=len;rw [v0,v4];omega) (by omega)
  have t3 : BEval R (.set 3 (reg 3+3)) z 1 d := setValue z ⟨a3,by change 3<R;omega⟩ (by change z.mem 3+3=q+3;rw [z3])
  refine ⟨d,.seq t0 (.seq t1 (.seq t2 (.seq t3 (.skip _)))),by simp [d,NatState.put],?_,rfl,rfl,?_⟩
  · intro j jj
    have bound : j < 3 := jj
    interval_cases j
    · rw [show q+0=q by omega,keep z 3 _ q (by omega),keep v (q+2) _ q (by omega),keep u (q+1) _ q (by omega)]
      simp [u,NatState.put]
    · rw [keep z 3 _ (q+1) (by omega),keep v (q+2) _ (q+1) (by omega)];simp [v,NatState.put]
    · rw [keep z 3 _ (q+2) (by omega)];simp [z,NatState.put]
  · intro j reg3 elsewhere
    exact (keep _ _ _ _ reg3).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans (keep _ _ _ _ (by omega))))
private theorem arrCat {m : ℕ → ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hl : i < (a++b).length := by simp;omega
      rw [h i hl,getElem!_pos (a++b) i hl,getElem!_pos a i hi,List.getElem_append_left hi]
    · intro i hi
      have hl : a.length+i < (a++b).length := by simp;omega
      rw [Nat.add_assoc,h (a.length+i) hl,getElem!_pos (a++b) (a.length+i) hl,getElem!_pos b i hi,List.getElem_append_right (by omega : a.length≤a.length+i)]
      simp
  · rintro ⟨hl,hr⟩ i hi
    rw [List.length_append] at hi
    by_cases small : i < a.length
    · rw [hl _ small,getElem!_pos a i small,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_left small]
    · have good : i-a.length < b.length := by omega
      rw [show p+i=p+a.length+(i-a.length) by omega,hr _ good,getElem!_pos b (i-a.length) good,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_right (by omega)]

private theorem repeated {m : ℕ→ℕ} {a n k : ℕ} (form : wordsAt m a (List.replicate n k)) (i : ℕ) (h : i < n) : m (a+i)=k := by
  have j : i < (List.replicate n k).length := by simpa using h
  rw [form i j,getElem!_pos (List.replicate n k) i j,List.getElem_replicate]

private theorem bucketLoop (R a lim q : ℕ) (bs : List Item) (s : NatState) (fits : Fits R a lim q bs) (good : Good bs)
    (r0 : s.mem 0=a) (r1 : s.mem 1=lim) (r3 : s.mem 3=q) (stored : wordsAt s.mem a (tags bs)) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*(tags bs).length+12*bs.length+1 ∧ BEval R program s cost d ∧
      d.mem 0=lim ∧ d.mem 1=lim ∧ d.mem 3=q+3*bs.length ∧ wordsAt d.mem q (records a bs) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128≤j → (j < q ∨ q+3*bs.length≤j) → d.mem j=s.mem j := by
  induction bs generalizing a q s with
  | nil =>
    obtain ⟨floor,_,len,lR,_,_,_⟩:=fits
    have same : a=lim := by simpa [tags] using len
    have a1 : s.mem 0=lim := r0.trans same
    have endRun : BEval R program s 1 s := .stop ⟨atReg s (by decide) lR a1,atReg s (by decide) lR r1⟩
      (by change s.mem 1 ≤ s.mem 0;rw [a1,r1])
    refine ⟨1,s,by simp [tags],endRun,a1,r1,by simpa using r3,?_,rfl,rfl,fun _ _ _=>rfl⟩
    simp [NativeErrataBuckets.records,wordsAt]
  | cons g bs ih =>
    obtain ⟨k,len⟩:=g
    obtain ⟨aLo,qLo,length,lR,qR,away,tagR⟩:=fits
    obtain ⟨positive,order⟩:=good
    obtain ⟨ordered,order'⟩:=List.pairwise_cons.mp order
    have cap : k<R := tagR (k,len) (by simp)
    have lenPos : 0<len := positive (k,len) (by simp)
    have length' : a+len+(tags bs).length=lim := by
      simpa [tags,Nat.add_assoc] using length
    have qR' : q+3+3*bs.length<R := by simp at qR;omega
    have tagsEq : tags ((k,len)::bs)=List.replicate len k++tags bs := rfl
    rw [tagsEq] at stored
    obtain ⟨first,rest⟩:=arrCat.mp stored
    have tailData : wordsAt s.mem (a+len) (tags bs) := by simpa using rest
    have aR : a<R := by omega
    have firstVal : s.mem a=k := by simpa using repeated first 0 lenPos
    obtain ⟨v,start,v0,v4,v5,v6,vi,vo,vframe⟩:=prepareRun R a lim k s aLo aR lR cap r0 r1 firstVal
    have same (j : ℕ) (hi : 128≤j) : v.mem j=s.mem j := vframe j (by omega) (by omega) (by omega)
    have equal (i : ℕ) (hi : i < len) : v.mem (a+i)=k := (same _ (by omega)).trans (repeated first i hi)
    have diff : a+len < lim → k < v.mem (a+len) ∧ v.mem (a+len)<R := by
      intro h
      cases eq : bs with
      | nil =>
        simp [eq,tags] at length'
        omega
      | cons b ts =>
        obtain ⟨k',l'⟩:=b
        have mem : (k',l')∈bs := by simp [eq]
        have read : s.mem (a+len)=k' := by
          rw [eq] at tailData
          change wordsAt s.mem (a+len) (List.replicate l' k'++tags ts) at tailData
          have pos : 0<l' := positive _ (List.mem_cons_of_mem _ mem)
          simpa using repeated (arrCat.mp tailData).1 0 pos
        rw [same _ (by omega),read]
        exact ⟨ordered _ mem,tagR _ (List.mem_cons_of_mem _ mem)⟩
    obtain ⟨n,u,nt,scanExec,u0,ui,uo,uframe⟩:=scanRun R a lim k len v aLo (by omega) lR cap v0 v5 v6 equal diff
    have u1 : u.mem 1=lim := (uframe _ (by decide) (by decide)).trans ((vframe _ (by decide) (by decide) (by decide)).trans r1)
    have u3 : u.mem 3=q := (uframe _ (by decide) (by decide)).trans ((vframe _ (by decide) (by decide) (by decide)).trans r3)
    have u4 : u.mem 4=a := (uframe _ (by decide) (by decide)).trans v4
    have u5 : u.mem 5=k := (uframe _ (by decide) (by decide)).trans v5
    obtain ⟨z,saveExec,z3,firstRecord,zi,zo,zframe⟩:=saveRun R q k a len u qLo (by omega) cap (by omega) u3 u5 u4 u0
    have z0 : z.mem 0=a+len := (zframe _ (by decide) (.inl (by omega))).trans u0
    have z1 : z.mem 1=lim := (zframe _ (by decide) (.inl (by omega))).trans u1
    have kept (j : ℕ) (lo : 128≤j) (other : j < q ∨ q+3≤j) : z.mem j=s.mem j :=
      (zframe j (by omega) other).trans ((uframe j (by omega) (by omega)).trans (same j lo))
    have apart : lim≤q ∨ q+3+3*bs.length≤a := by simpa [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using away
    have fits' : Fits R (a+len) lim (q+3) bs := ⟨by omega,by omega,length',lR,qR',
      apart.elim (fun h=>.inl (by omega)) (fun h=>.inr (by omega)),fun b hb=>tagR b (List.mem_cons_of_mem _ hb)⟩
    have keys : wordsAt z.mem (a+len) (tags bs) := by
      intro i hi
      have pick : a+len+i < lim := by omega
      exact (kept _ (by omega) (apart.elim (fun _=>.inl (by omega)) (fun _=>.inr (by omega)))).trans (tailData i hi)
    obtain ⟨m,d,mt,restExec,d0,d1,d3,table,di,doo,frame⟩:=ih (a+len) (q+3) z fits'
      ⟨fun b hb=>positive b (List.mem_cons_of_mem _ hb),order'⟩ z0 z1 z3 keys
    have test : (reg 0).small R s.mem ∧ (reg 1).small R s.mem := ⟨atReg s (by decide) aR r0,atReg s (by decide) lR r1⟩
    have yes : (reg 0).eval s.mem < (reg 1).eval s.mem := by change s.mem 0 < s.mem 1; rw [r0,r1];omega
    have one : BEval R step s (3+(n+4)) z := .seq start (.seq scanExec saveExec)
    refine ⟨1+(3+(n+4))+m,d,?_,.more test yes one restExec,d0,d1,?_,?_,di.trans (zi.trans (ui.trans vi)),doo.trans (zo.trans (uo.trans vo)),?_⟩
    · simp [tags] at *;omega
    · simp at *;omega
    · change wordsAt d.mem q ([k,a,len]++records (a+len) bs)
      refine arrCat.mpr ⟨?_,table⟩
      intro i hi
      have small : i < 3 := hi
      exact (frame _ (by omega) (.inl (by omega))).trans (firstRecord i hi)
    · intro j low outside
      have stay : j < q ∨ q+3+3*bs.length≤j := by simpa [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using outside
      exact (frame j low (stay.elim (fun _=>.inl (by omega)) (fun _=>.inr (by omega)))).trans
        (kept j low (stay.elim (fun _=>.inl (by omega)) (fun _=>.inr (by omega))))

theorem solution : NativeErrataBuckets.Spec := by
  refine ⟨bucketLoop,?_,gatherCorrect⟩
  dsimp [NativeErrataBuckets.program,NativeErrataBuckets.step,setup,scan,advance,save,cmds,incr,Cmd.room,Expr.need]
  decide
