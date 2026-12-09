-- Prove2me | solution 1 for DynApproxIdx.Main.native_ordered_sequence_splice
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:41:57.920663+00:00
-- url     : https://prove2.me/submissions/de64c1e3-271f-4067-b045-a94750c401e8

import Definitions.hex_75.hex_19.Def_DynApproxIdx_Main_NativePersistentSplice
import Theorems.hex_d0.hex_01.Thm_DynApproxIdx_Main_native_signature_rank_split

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
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (before _ p).2;omega
private theorem copyRoot {R B top} (s : NatState) (src dst : ℕ) (x : Table) (sh : src<64) (dh : dst<64)
    (cap : top<R) (p : optionPlaced B R top s src x) :
    ∃ d : NatState,BEval R (.set dst (reg src)) s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧ optionPlaced B R top d dst x ∧
      ∀j,j≠dst → d.mem j=s.mem j := by
  let d := s.put dst (s.mem src)
  have keep (j : ℕ) (n : j≠dst) : d.mem j=s.mem j := by simp [d,NatState.put,Function.update_of_ne n]
  exact ⟨d,.set ⟨Or.inl sh,optFits x s src p cap⟩,rfl,rfl,optTransport x s d src dst p le_rfl (by simp [d,NatState.put])
    (fun j hj _ => keep j (by omega)),keep⟩

private theorem divideRun {R B top} (r ordinal : ℕ) (_rl : 40≤r) (rh : r<64) (ol : 40≤ordinal) (oh : ordinal<64)
    (x : Table) (n : ℕ) (s : NatState) (bf : B<R) (cap : top+divideWords n x<R) (cf : optCount x<R) (nf : n<R)
    (good : Sound orderOps x) (free : s.mem 6=top) (ord : s.mem ordinal=n) (root : optionPlaced B R top s r x) :
    let cut:=divide orderOps x n
    ∃ (cost words : ℕ) (d : NatState),cost≤divideTicks n x ∧ words≤divideWords n x ∧ BEval R (nativeDivide r ordinal) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ optionPlaced B R (top+words) d 40 cut.1 ∧
      optionPlaced B R (top+words) d 41 cut.2 ∧ Sound orderOps cut.1 ∧ Sound orderOps cut.2 ∧ optCount cut.1+optCount cut.2=optCount x ∧
      ∀j,j∉splitRegisters → (j<top ∨ top+words≤j) → d.mem j=s.mem j := by
  have tcap : top<R := by omega
  have cond : (reg r).small R s.mem := ⟨Or.inl rh,optFits x s r root tcap⟩
  have zero : (0 : Expr).small R s.mem := by change 0<R;omega
  cases x with
  | none =>
    change s.mem r=0 at root
    let u:=s.put 40 0
    let d:=u.put 41 0
    have fst : BEval R (.set 40 0) s 1 u := .set zero
    have snd : BEval R (.set 41 0) u 1 d := .set (by change 0<R;omega)
    have f (j : ℕ) (j40 : j≠40) (j41 : j≠41) : d.mem j=s.mem j := by simp [d,u,NatState.put,Function.update_of_ne,j40,j41]
    have act : BEval R (nativeDivide r ordinal) s 3 d := Executes.no (a:=(0 : Expr)) (b:=reg r) (s:=s) ⟨zero,cond⟩
      (by change s.mem r≤0;omega) (.seq fst snd)
    exact ⟨3,0,d,by change 3≤3;decide,by change 0≤0;decide,act,rfl,rfl,(f 6 (by decide) (by decide)).trans free,
      by change d.mem 40=0;simp [d,u,NatState.put],by change d.mem 41=0;simp [d,NatState.put],good,good,rfl,
      fun j nr _ => by simp [splitRegisters] at nr;exact f j (by tauto) (by tauto)⟩
  | some t =>
    have lo := (before _ root).1
    let u:=s.put 38 (s.mem r)
    let v:=u.put 35 n
    have uf (j : ℕ) (ne : j≠38) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne ne]
    have vf (j : ℕ) (j35 : j≠35) (j38 : j≠38) : v.mem j=s.mem j := by simp [v,NatState.put,Function.update_of_ne j35,uf j j38]
    have uord := (uf ordinal (by omega)).trans ord
    have old : placed B R top v.mem (v.mem 38) (encode t) := by
      rw [show v.mem 38=s.mem r by simp [v,u,NatState.put]];exact monotonePlaced _ root le_rfl (fun j hj _ => vf j (by omega) (by omega))
    have fst : BEval R (.set 38 (reg r)) s 1 u := .set cond
    have snd : BEval R (.set 35 (reg ordinal)) u 1 v := by change BEval _ _ _ _ (u.put 35 n);rw [←uord];exact .set ⟨Or.inl oh,by omega⟩
    change top+(3*t.height+123*splitCost orderOps t n)<R at cap
    obtain ⟨c,w,d,ct,wt,splitRun,di,do',d6,l,b,gl,gb,pop,df⟩ := native_signature_rank_split.1.1 R B top n t.height t v bf
      (by omega) cf nf (good t (by simp)) ((vf 6 (by decide) (by decide)).trans free) (by simp [v,NatState.put]) old
    have act : BEval R (nativeDivide r ordinal) s (1+(1+(1+c))) d := Executes.yes (a:=(0 : Expr)) (b:=reg r) (s:=s) ⟨zero,cond⟩
      (by change 0<s.mem r;omega) (.seq fst (.seq snd splitRun))
    refine ⟨_,w,d,by change _≤14*t.height+187*splitCost orderOps t n+9;omega,wt,act,di,do',d6,l,b,gl,gb,pop,?_⟩
    intro j nr range
    exact (df _ nr range).trans (vf j (by simp [splitRegisters] at nr;tauto) (by simp [splitRegisters] at nr;tauto))

private theorem keepRoot {B R top w j : ℕ} {s d : NatState} {regs : Finset ℕ} (x : Table) (p : optionPlaced B R top s j x)
    (big : 128 ≤ top) (low : j<64) (nr : j∉regs) (small : ∀k,128 ≤ k → k∉regs)
    (frame : ∀k,k∉regs → (k<top ∨ top+w≤k) → d.mem k=s.mem k) : optionPlaced B R (top+w) d j x :=
  optTransport _ _ _ _ _ p (by omega) (frame _ nr (Or.inl (by omega))) (fun k hk lt => frame _ (small _ hk) (Or.inl lt))
private theorem splitLow (j : ℕ) (hj : 128 ≤ j) : j∉splitRegisters := by simp [splitRegisters,joinWorkRegs];omega
private theorem catLow (dst : ℕ) (dh : dst<64) (j : ℕ) (hj : 128 ≤ j) : j∉callRegisters dst := by simp [callRegisters,joinWorkRegs];omega
private theorem programRoom : nativeSplice.room := by
  have divideRoom (r i : ℕ) : (nativeDivide r i).room := by
    exact ⟨⟨by decide,by change 65+1≤128;decide⟩,⟨⟨by decide,by change 64+1≤128;decide⟩,
      ⟨by decide,by change 64+1≤128;decide⟩,native_signature_rank_split.1.2⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩
  exact ⟨divideRoom 50 52,⟨by decide,by decide⟩,divideRoom 41 53,native_signature_rank_split.2.2.2 54 51 55 (by decide),
    native_signature_rank_split.2.2.2 55 41 54 (by decide)⟩

private theorem spliceProgram : NativePersistentSpliceSpec := by
  refine ⟨?_,programRoom⟩
  intro R B top i n x repl s bf big cap count ix del xg rg free si sn xr rr
  let a:=divide orderOps x i
  let b:=divide orderOps a.2 n
  let both:=cat orderOps a.1 repl
  change top+(divideWords i x+divideWords n a.2+41*joinCost a.1 repl+41*joinCost both b.2)<R at cap
  obtain ⟨k,w,u,kt,wt,one,ui,uo,u6,left,right,lg,rg',pop1,uf⟩ := divideRun 50 52 (by decide) (by decide) (by decide) (by decide) x i s
    bf (by omega) (by omega) ix xg free si xr
  change optCount a.1+optCount a.2=optCount x at pop1
  have repU := keepRoot repl rr big (by decide) (by decide : 51∉splitRegisters) splitLow uf
  obtain ⟨v,save,vi,vo,leftV,vf⟩ := copyRoot u 40 54 a.1 (by decide) (by decide) (by omega) left
  have rightV := optTransport a.2 u v 41 41 right le_rfl (vf 41 (by decide)) (fun j hj _ => vf j (by omega))
  have repV := optTransport repl u v 51 51 repU le_rfl (vf 51 (by decide)) (fun j hj _ => vf j (by omega))
  have v53 := (vf 53 (by decide)).trans ((uf 53 (by decide) (Or.inl (by omega))).trans sn)
  obtain ⟨m,z,f,mt,zt,two,fi,fo,f6,_,suffix,_,sg,pop2,ff⟩ := divideRun 41 53 (by decide) (by decide) (by decide) (by decide)
    a.2 n v bf (by omega) (by omega) del rg' ((vf 6 (by decide)).trans u6) v53 rightV
  change optCount b.1+optCount b.2=optCount a.2 at pop2
  have leftF := keepRoot a.1 leftV (by omega) (by decide) (by decide : 54∉splitRegisters) splitLow ff
  have repF := keepRoot repl repV (by omega) (by decide) (by decide : 51∉splitRegisters) splitLow ff
  obtain ⟨m1,w1,d,mt1,wt1,cat1,di,do',d6,dRoot,dg,df⟩ := native_signature_rank_split.2.1 R B (top+w+z) 54 51 55 a.1 repl f
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bf (by omega) (by omega) (by omega) lg rg f6 leftF repF
  have bothCount : optCount both=optCount a.1+optCount repl := native_signature_rank_split.2.2.1 _ _ lg rg
  have suf := keepRoot b.2 suffix (by omega) (by decide) (by decide : 41∉callRegisters 55) (catLow 55 (by decide)) df
  obtain ⟨m2,w2,e,mt2,wt2,cat2,ei,eo,e6,endRoot,eg,ef⟩ := native_signature_rank_split.2.1 R B (top+w+z+w1) 55 41 54 both b.2 d
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bf (by omega) (by omega) (by omega) dg sg d6 dRoot suf
  have outCount := native_signature_rank_split.2.2.1 both b.2 dg sg
  have total : top+w+z+w1+w2=top+(w+z+w1+w2) := by omega
  refine ⟨_,w+z+w1+w2,e,?_,?_,.seq one (.seq save (.seq two (.seq cat1 cat2))),ei.trans (di.trans (fi.trans (vi.trans ui))),
    eo.trans (do'.trans (fo.trans (vo.trans uo))),e6.trans total,?_,eg,?_,?_⟩
  · change _≤divideTicks i x+1+divideTicks n a.2+60*joinCost a.1 repl+60*joinCost both b.2;omega
  · change _≤divideWords i x+divideWords n a.2+41*joinCost a.1 repl+41*joinCost both b.2;omega
  · rwa [total] at endRoot
  · change optCount (cat orderOps both b.2)≤optCount x+optCount repl;omega
  · intro j nr range
    simp only [spliceRegisters,Finset.mem_insert,not_or] at nr
    have g54 : j∉callRegisters 54 := by simp [splitRegisters,joinWorkRegs] at nr;simp [callRegisters,joinWorkRegs];tauto
    have g55 : j∉callRegisters 55 := by simp [splitRegisters,joinWorkRegs] at nr;simp [callRegisters,joinWorkRegs];tauto
    exact (ef j g54 (by omega)).trans ((df _ g55 (by omega)).trans ((ff _ nr.2.2 (by omega)).trans ((vf _ nr.1).trans (uf _ nr.2.2 (by omega)))))

namespace SignatureSpliceFacts
open DynApproxIdx.Main.MeasuredSequence
variable {α β : Type} {o : Ops α β}
theorem cache {h : ℕ} {t : Tree α β} (ok : Good o h t) :
    t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h := by
  induction ok with
  | leaf => simp [tip,DynApproxIdx.Main.MeasuredSequence.Tree.height,Tree.count,Tree.contents]
  | @two n a b va vb ia ib =>
    change a.height+1=n+1 ∧ a.count+b.count=(a.contents++b.contents).length ∧
      2^(n+1) ≤ a.count+b.count ∧ a.count+b.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
  | @three n a b c va vb vc ia ib ic =>
    change a.height+1=n+1 ∧ a.count+b.count+c.count=(a.contents++b.contents++c.contents).length ∧
      2^(n+1) ≤ a.count+b.count+c.count ∧ a.count+b.count+c.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
private theorem oriented_pair (o : Ops α β) (r : Bool) (a b : Tree α β) :
    oriented r (pairAt o r a b)=oriented r a++oriented r b := by cases r <;> simp [oriented,pairAt,pair,Tree.contents]
private theorem oriented_triple (o : Ops α β) (r : Bool) (a b c : Tree α β) :
    oriented r (tripleAt o r a b c)=oriented r a++oriented r b++oriented r c := by cases r <;> simp [oriented,tripleAt,triple,Tree.contents,List.append_assoc]
private theorem valid_pair (r : Bool) {h : ℕ} {a b : Tree α β} (x : Good o h a) (y : Good o h b) :
    Good o (h+1) (pairAt o r a b) := by cases r <;> first | exact .two x y | exact .two y x
private theorem valid_triple (r : Bool) {h : ℕ} {a b c : Tree α β} (x : Good o h a) (y : Good o h b) (z : Good o h c) :
    Good o (h+1) (tripleAt o r a b c) := by cases r <;> first | exact .three x y z | exact .three z y x

private theorem spine_ok (r : Bool) (gap height : ℕ) {t s : Tree α β}
    (ht : Good o (height+gap) t) (hs : Good o height s) :
    (spine o r gap t s).good o (height+gap) ∧ (spine o r gap t s).contents r=oriented r t++oriented r s := by
  induction gap generalizing t with
  | zero => exact ⟨⟨ht,hs⟩,rfl⟩
  | succ f ih =>
    cases ht with
    | two ha hb =>
      rename_i a b
      cases r
      · obtain ⟨g,e⟩ := ih hb
        cases eq : spine o false f b s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_false,Pack.good,Pack.contents,oriented_pair]
          refine ⟨valid_pair false ha g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,Bool.false_eq_true,ite_false,Pack.good,Pack.contents,oriented_triple]
          refine ⟨valid_triple false ha g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,ite_true,Pack.good,Pack.contents,oriented_pair]
          refine ⟨valid_pair true hb g,?_⟩
          simp only [oriented,Tree.contents,ite_true,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [pair,spine,eq,ite_true,Pack.good,Pack.contents,oriented_triple]
          refine ⟨valid_triple true hb g.1 g.2,?_⟩
          simp only [oriented,Tree.contents,ite_true,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => b.contents.reverse++z) e
    | three ha hb hc =>
      rename_i a b c
      cases r
      · obtain ⟨g,e⟩ := ih hc
        cases eq : spine o false f c s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_false,Pack.good,Pack.contents,oriented_triple]
          refine ⟨valid_triple false ha hb g,?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,Bool.false_eq_true,ite_false,Pack.good,Pack.contents,oriented_pair]
          refine ⟨And.intro (valid_pair false ha hb) (valid_pair false g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,Bool.false_eq_true,ite_false,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => a.contents++b.contents++z) e
      · obtain ⟨g,e⟩ := ih ha
        cases eq : spine o true f a s with
        | one z =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,ite_true,Pack.good,Pack.contents,oriented_triple]
          refine ⟨valid_triple true hc hb g,?_⟩
          simp only [oriented,Tree.contents,ite_true,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
        | two z y =>
          simp only [eq,Pack.good,Pack.contents] at g e
          simp only [triple,spine,eq,ite_true,Pack.good,Pack.contents,oriented_pair]
          refine ⟨And.intro (valid_pair true hc hb) (valid_pair true g.1 g.2),?_⟩
          simp only [oriented,Tree.contents,ite_true,List.reverse_append] at e ⊢
          simp only [List.append_assoc] at *
          simpa only [List.append_assoc] using congrArg (fun z => c.contents.reverse++b.contents.reverse++z) e
private theorem finish_ok (rev : Bool) (h : ℕ) (k : Pack α β) (g : k.good o h) :
    (∃ h', Good o h' (finish o rev k)) ∧ oriented rev (finish o rev k)=k.contents rev := by
  cases k with
  | one x => exact ⟨⟨h,g⟩,rfl⟩
  | two a b => exact ⟨⟨_,valid_pair rev g.1 g.2⟩,oriented_pair ..⟩
private theorem join_ok {a b : Tree α β} (ha : Good o a.height a) (hb : Good o b.height b) :
    Good o (join o a b).height (join o a b) ∧ (join o a b).contents=a.contents++b.contents := by
  unfold join
  split
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok false (a.height-b.height) b.height (by rwa [show b.height+(a.height-b.height)=a.height by omega]) hb
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok false _ _ g
    exact ⟨(cache v).1.symm ▸ v,f.trans e⟩
  · rename_i h
    obtain ⟨g,e⟩ := spine_ok true (b.height-a.height) a.height (by rwa [show a.height+(b.height-a.height)=b.height by omega]) ha
    obtain ⟨⟨k,v⟩,f⟩ := finish_ok true _ _ g
    have eq := congrArg List.reverse (f.trans e)
    exact ⟨(cache v).1.symm ▸ v,by simpa [oriented] using eq⟩
private theorem some_ok {h : ℕ} {a : Tree α β} (v : Good o h a) : Sound o (some a) := by
  intro t ht;rcases Option.mem_some_iff.mp ht with rfl;exact (cache v).1.symm ▸ v
private theorem no_tree : Sound o (none : Seq α β) := by simp [Sound]
theorem cat_ok (a b : Seq α β) (ha : Sound o a) (hb : Sound o b) :
    Sound o (cat o a b) ∧ flatten (cat o a b)=flatten a++flatten b := by
  cases a with
  | none => exact ⟨hb,rfl⟩
  | some a =>
    cases b with
    | none => exact ⟨ha,by simp [cat,flatten]⟩
    | some b =>
      obtain ⟨g,e⟩ := join_ok (ha a rfl) (hb b rfl)
      exact ⟨some_ok g,by simp [cat,flatten,e]⟩
private theorem flat_some (x : Tree α β) : flatten (some x)=x.contents := by simp [flatten]
theorem split_ok {h : ℕ} {t : Tree α β} (g : Good o h t) (n : ℕ) :
    let a := split o t n
    Sound o a.1 ∧ Sound o a.2 ∧ flatten a.1=t.contents.take n ∧ flatten a.2=t.contents.drop n := by
  induction g generalizing n with
  | leaf x =>
    cases n with
    | zero => exact ⟨no_tree,some_ok (.leaf x),rfl,by simp [split,flatten,tip,Tree.contents]⟩
    | succ n => exact ⟨some_ok (.leaf x),no_tree,by simp [split,flatten,tip,Tree.contents],by simp [split,flatten,tip,Tree.contents]⟩
  | @two h a b ga gb ia ib =>
    have la := (cache ga).2.1
    simp only [pair,split,Tree.contents]
    by_cases small : n ≤ a.count
    · simp only [small,ite_true]
      obtain ⟨x,y,l,r⟩ := ia n
      obtain ⟨ok,eq⟩ := cat_ok _ _ y (some_ok gb)
      have inside : n ≤ a.contents.length := by omega
      exact ⟨by simpa [small] using x,by simpa [small] using ok,
        by simpa [pair,Tree.contents,split,small,List.take_append_of_le_length inside] using l,
        by simpa [pair,Tree.contents,split,small,flat_some,List.drop_append,←la,Nat.sub_eq_zero_of_le small] using eq.trans (congrArg (·++flatten (some b)) r)⟩
    · simp only [small,ite_false]
      obtain ⟨x,y,l,r⟩ := ib (n-a.count)
      obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok ga) x
      have inside : a.contents.length ≤ n := by omega
      exact ⟨by simpa [small] using ok,by simpa [small] using y,
        by simpa [pair,Tree.contents,split,small,flat_some,List.take_append,la,List.take_of_length_le inside] using eq.trans (congrArg (flatten (some a)++·) l),
        by simpa [pair,Tree.contents,split,small,List.drop_append,la,List.drop_eq_nil_of_le inside] using r⟩
  | @three h a b c ga gb gc ia ib ic =>
    have la := (cache ga).2.1
    have lb := (cache gb).2.1
    simp only [triple,split,Tree.contents]
    by_cases left : n ≤ a.count
    · simp only [left,ite_true]
      obtain ⟨x,y,l,r⟩ := ia n
      obtain ⟨ok,eq⟩ := cat_ok _ _ y (some_ok (Good.two gb gc))
      have inside : n ≤ a.contents.length := by omega
      rw [List.append_assoc,List.take_append_of_le_length inside,List.drop_append,←la,Nat.sub_eq_zero_of_le left,List.drop_zero]
      exact ⟨x,ok,l,by simpa [flat_some,pair,Tree.contents,r] using eq⟩
    · have amax : a.contents.length ≤ n := by omega
      simp only [left,ite_false,List.append_assoc,List.take_append,List.drop_append,List.take_of_length_le amax,List.drop_eq_nil_of_le amax,List.nil_append,←la]
      by_cases mid : n ≤ a.count+b.count
      · simp only [mid,ite_true]
        obtain ⟨x,y,l,r⟩ := ib (n-a.count)
        obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok ga) x
        obtain ⟨ok',eq'⟩ := cat_ok _ _ y (some_ok gc)
        have bm : n-a.count ≤ b.contents.length := by omega
        exact ⟨ok,ok',by simpa [flat_some,l,List.take_of_length_le (le_rfl),List.take_append_of_le_length bm,List.take_of_length_le amax,←la,←lb,Nat.sub_eq_zero_of_le (by omega : n-a.count ≤ b.count)] using eq,
          by simpa [flat_some,r,←lb,Nat.sub_eq_zero_of_le (by omega : n-a.count ≤ b.count)] using eq'⟩
      · simp only [mid,ite_false]
        obtain ⟨x,y,l,r⟩ := ic (n-a.count-b.count)
        obtain ⟨ok,eq⟩ := cat_ok _ _ (some_ok (Good.two ga gb)) x
        have bm : b.contents.length ≤ n-a.count := by omega
        exact ⟨ok,y,by simpa [flat_some,pair,Tree.contents,l,List.take_of_length_le bm,List.append_assoc,←lb] using eq,
          by simpa [List.drop_eq_nil_of_le bm,←lb] using r⟩
private def Fits (z : Seq α β) (h : ℕ) := ∀ t∈z, t.height ≤ h
private theorem bounded_cat (a b : Seq α β) (h : ℕ) (av : Fits a h) (bv : Fits b h) :
    joinCost a b ≤ 1+h := by
  cases a with
  | none => simp [joinCost]
  | some a =>
    cases b with
    | none => simp [joinCost]
    | some b =>
      have aa := av a rfl
      have bb := bv b rfl
      simp only [joinCost];omega
private theorem small_tree (v : Seq α β) (h : ℕ) (ok : Sound o v) (size : (flatten v).length ≤ 3^h) :
    Fits v (2*h) := by
  intro t ht
  cases v with
  | none => contradiction
  | some node =>
    obtain rfl := Option.mem_some_iff.mp ht
    have facts := cache (ok node rfl)
    rw [flat_some] at size
    have lim : 3^h ≤ 2^(2*h) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (facts.2.2.1.trans (facts.2.1 ▸ size.trans lim))
private theorem parts_fit {n h : ℕ} {a : Tree α β} (ga : Good o h a) :
    Fits (split o a n).1 (2*h) ∧ Fits (split o a n).2 (2*h) := by
  have ⟨x,y,l,r⟩ := split_ok ga n
  have ca := cache ga
  exact ⟨small_tree _ h x (by rw [l,List.length_take];omega),small_tree _ h y (by rw [r,List.length_drop];omega)⟩
private theorem fits_single {h : ℕ} {a : Tree α β} (ga : Good o h a) : Fits (some a) (2*h+1) := by
  intro t ht;obtain rfl := Option.mem_some_iff.mp ht;have := (cache ga).1;omega
private theorem fits_pair {h : ℕ} {a b : Tree α β} (ga : Good o h a) (gb : Good o h b) : Fits (some (pair o a b)) (2*h+1) := by
  intro t ht;obtain rfl := Option.mem_some_iff.mp ht;have := (cache (Good.two ga gb)).1;omega
private theorem fits_succ {s : Seq α β} {h : ℕ} (f : Fits s h) : Fits s (h+1) :=
  fun t ht => Nat.le_succ_of_le (f t ht)
theorem split_cost {h : ℕ} {t : Tree α β} (g : Good o h t) (n : ℕ) :
    splitCost o t n ≤ 4*(h+1)^2 := by
  induction g generalizing n with
  | leaf => simp [tip,splitCost]
  | @two h a b ga gb ia ib =>
    simp only [pair,splitCost]
    split
    · have co := bounded_cat _ _ _ (fits_succ (parts_fit (n:=n) ga).2) (fits_single gb)
      have := ia n;nlinarith
    · have co := bounded_cat _ _ _ (fits_single ga) (fits_succ (parts_fit (n:=n-a.count) gb).1)
      have := ib (n-a.count);nlinarith
  | @three h a b c ga gb gc ia ib ic =>
    simp only [triple,splitCost]
    split
    · have co := bounded_cat _ _ _ (fits_succ (parts_fit (n:=n) ga).2) (fits_pair gb gc)
      have := ia n;nlinarith
    · split
      · have ⟨x,y⟩ := parts_fit (n:=n-a.count) gb
        have co := bounded_cat _ _ _ (fits_single ga) (fits_succ x)
        have co' := bounded_cat _ _ _ (fits_succ y) (fits_single gc)
        have := ib (n-a.count);nlinarith
      · have co := bounded_cat _ _ _ (fits_pair ga gb) (fits_succ (parts_fit (n:=n-a.count-b.count) gc).1)
        have := ic (n-a.count-b.count);nlinarith

end SignatureSpliceFacts

private theorem flatCount (x : Table) (good : Sound orderOps x) : optCount x=(flatten x).length := by
  cases x with
  | none => rfl
  | some t => simpa [flatten,optCount] using (SignatureSpliceFacts.cache (good t (by simp))).2.1
private theorem cutFacts (x : Table) (n : ℕ) (g : Sound orderOps x) :
    let p:=divide orderOps x n
    Sound orderOps p.1 ∧ Sound orderOps p.2 ∧ optCount p.1+optCount p.2=optCount x := by
  cases x with
  | none => exact ⟨g,g,rfl⟩
  | some t =>
    obtain ⟨a,b,l,r⟩:=SignatureSpliceFacts.split_ok (g t (by simp)) n
    refine ⟨a,b,?_⟩
    change optCount (split orderOps t n).1+optCount (split orderOps t n).2=optCount (some t)
    rw [flatCount _ a,flatCount _ b,l,r,flatCount _ g]
    simp [flatten];omega
private theorem heightFit {N} (x : Node) (ok : Good orderOps x.height x) (width : x.count≤N) (pos : 0<N) : x.height≤Nat.log 2 N :=
  (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr ((SignatureSpliceFacts.cache ok).2.2.1.trans width)
private theorem cutBound {N} (x : Table) (n : ℕ) (ok : Sound orderOps x) (width : optCount x≤N) (pos : 0<N) :
    divideWords n x≤500*(Nat.log 2 N+1)^2 ∧ divideTicks n x≤780*(Nat.log 2 N+1)^2 := by
  have lin : Nat.log 2 N+1≤(Nat.log 2 N+1)^2 := by nlinarith
  cases x with
  | none => exact ⟨Nat.zero_le _,by change 3≤_;omega⟩
  | some a =>
    have g:=ok a (by simp)
    have h:=heightFit a g width pos
    have c:=SignatureSpliceFacts.split_cost g n
    have sq : (a.height+1)^2≤(Nat.log 2 N+1)^2 := Nat.pow_le_pow_left (by omega) _
    change 3*a.height+123*splitCost orderOps a n≤_ ∧ 14*a.height+187*splitCost orderOps a n+9≤_
    constructor <;> omega
private theorem joinBound {N} (x y : Table) (xg : Sound orderOps x) (yg : Sound orderOps y) (xw : optCount x≤N) (yw : optCount y≤N)
    (pos : 0<N) : joinCost x y≤Nat.log 2 N+1 := by
  cases x with
  | none => simp [joinCost]
  | some a =>
    cases y with
    | none => simp [joinCost]
    | some b =>
      have ah:=heightFit a (xg a (by simp)) xw pos
      have bh:=heightFit b (yg b (by simp)) yw pos
      change 1+max (a.height-b.height) (b.height-a.height)≤_;omega

theorem solution : NativePersistentSpliceSpec ∧
    ∀ (x repl : Table) (i n : ℕ), Sound orderOps x → Sound orderOps repl →
      let L:=Nat.log 2 (optCount x+optCount repl+1)+1
      spliceWords x repl i n≤1100*L^2 ∧ spliceTicks x repl i n≤1700*L^2 := by
  refine ⟨spliceProgram,?_⟩
  intro x repl i n gx gr
  let N:=optCount x+optCount repl+1
  have pos : 0<N := by dsimp [N];omega
  let a:=divide orderOps x i
  let b:=divide orderOps a.2 n
  let both:=cat orderOps a.1 repl
  obtain ⟨gl,gR,n1⟩:=cutFacts x i gx
  obtain ⟨_,gs,n2⟩:=cutFacts a.2 n gR
  change optCount a.1+optCount a.2=optCount x at n1
  change optCount b.1+optCount b.2=optCount a.2 at n2
  have gb := (SignatureSpliceFacts.cat_ok a.1 repl gl gr).1
  have cb : optCount both=optCount a.1+optCount repl := native_signature_rank_split.2.2.1 _ _ gl gr
  obtain ⟨w1,t1⟩ := cutBound (N:=N) x i gx (by dsimp [N];omega) pos
  obtain ⟨w2,t2⟩ := cutBound (N:=N) a.2 n gR (by dsimp [N];omega) pos
  have j1 := joinBound (N:=N) a.1 repl gl gr (by dsimp [N];omega) (by dsimp [N];omega) pos
  have j2 := joinBound (N:=N) both b.2 gb gs (by dsimp [N];omega) (by dsimp [N];omega) pos
  have lin : Nat.log 2 N+1≤(Nat.log 2 N+1)^2 := by nlinarith
  change divideWords i x+divideWords n a.2+41*joinCost a.1 repl+41*joinCost both b.2≤1100*(Nat.log 2 N+1)^2 ∧
    divideTicks i x+1+divideTicks n a.2+60*joinCost a.1 repl+60*joinCost both b.2≤1700*(Nat.log 2 N+1)^2
  constructor <;> omega
