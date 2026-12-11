-- Prove2me | solution 1 for DynApproxIdx.Main.native_local_parse_patch_emission_with_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:43:22.385781+00:00
-- url     : https://prove2.me/submissions/6411d8c7-533c-4ee8-9c4e-c9a77613bbf6

import Definitions.hex_fb.hex_63.Def_DynApproxIdx_Main_NativePatchEmissionOrigin
import Theorems.hex_08.hex_94.Thm_DynApproxIdx_Main_native_run_parse_pass_with_source_provenance
import Theorems.hex_bd.hex_3d.Thm_DynApproxIdx_Main_native_intern_numeric_batch_with_source_provenance
import Theorems.hex_33.hex_aa.Thm_DynApproxIdx_Main_native_interned_parse_pass
import Theorems.hex_7c.hex_73.Thm_DynApproxIdx_Main_native_compressed_run_boundaries
import Theorems.hex_c3.hex_e4.Thm_DynApproxIdx_Main_native_numeric_parse_formation
import Theorems.hex_11.hex_91.Thm_DynApproxIdx_Main_native_numeric_batch_intern
import Theorems.hex_20.hex_81.Thm_DynApproxIdx_Main_interned_numeric_recompression
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
import Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence NativeOrderedLookup NativeRunBoundaries NativePatchEmission
open RangeTree.RAM.Expr (reg)

namespace PatchArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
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
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
theorem rootsSame {B R top m m' p} (a : Bin) (ok : placed B R top m p a)
    (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : SignatureProvenance.roots m' p a=SignatureProvenance.roots m p a := by
  induction a generalizing p with
  | tip k n => rfl
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    simp only [SignatureProvenance.roots]
    rw [same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),ia ha,ib hb]
end PatchArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact PatchArena.monotonePlaced _ p le heap
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (PatchArena.before _ p).2;omega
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
private theorem index_inj {L : List ParseSymbol} (u : L.Nodup) {i j : ℕ} {a b : ParseSymbol}
    (hi : L[i]?=some a) (hj : L[j]?=some b) : i=j ↔ a=b := by
  constructor
  · intro eq;subst j;exact Option.some.inj (hi.symm.trans hj)
  · intro eq;subst b
    obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hi
    exact (List.getElem?_inj len u).mp (hi.trans hj.symm)
private def rowRel (L : List ParseSymbol) (r : ℕ×ℕ) (s : FragmentRow) := L[r.1]?=some s.1 ∧ r.2=s.2
private theorem rows_ok (L : List ParseSymbol) (nd : L.Nodup) {ids : List ℕ} {ss : List ParseSymbol}
    (validIds : spells L ids ss) : List.Forall₂ (rowRel L) (rows ids) (parseRuns ss) := by
  induction validIds with
  | nil => exact .nil
  | @cons i x ids ss hi tail ih =>
    cases a : rows ids with
    | nil =>
      rw [a] at ih
      have b : parseRuns ss=[] := List.forall₂_nil_left_iff.mp ih
      simp only [rows,parseRuns,a,b];exact .cons ⟨hi,rfl⟩ .nil
    | cons rr rs =>
      obtain ⟨j,n⟩ := rr
      rw [a] at ih
      cases b : parseRuns ss with
      | nil => rw [b] at ih;cases ih
      | cons q qs =>
        obtain ⟨y,m⟩ := q
        rw [b] at ih
        cases ih with
        | cons h ht =>
          obtain ⟨h0,h1⟩ := h
          change L[j]?=some y at h0
          change n=m at h1
          have same := index_inj nd hi h0
          by_cases eq : i=j
          · have c := same.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_true]
            exact .cons ⟨h0,by simp [h1]⟩ ht
          · have c := same.not.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_false]
            exact .cons ⟨hi,rfl⟩ (.cons ⟨h0,h1⟩ ht)
private theorem run_items (L : List ParseSymbol) (nd : L.Nodup) (ids : List ℕ) (ss : List ParseSymbol) (rel : spells L ids ss) :
    List.Forall₂ (fun a s => target L a=some s) (runItems ids) (runLevel ss) := by
  have g := rows_ok L nd rel
  unfold runItems runLevel
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply g.imp
  intro r s h
  simp [target,decode,h.1,h.2]
private theorem half_items (L : List ParseSymbol) (side : ℕ → Bool) (S : Finset ParseSymbol)
    (test : ∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) (ids : List ℕ) (ss : List ParseSymbol) (g : spells L ids ss) :
    List.Forall₂ (fun a s => target L a=some s) (halfItems side ids) (halfLevel S ss) := by
  induction ids using halfItems.induct side generalizing ss with
  | case1 => cases g;exact .nil
  | case2 x =>
    cases g with
    | cons hi t => cases t;exact .cons hi .nil
  | case3 i j rest pass ih =>
    cases g with
    | cons a t => cases t with
      | cons b t =>
        have yes : side i=true ∧ side j=false := by simpa using pass
        have use := (test _ _ a).mp yes.1
        have no : _ ∉ S := fun h => by have := (test _ _ b).mpr h;rw [yes.2] at this;contradiction
        simp only [halfItems,pass,ite_true,halfLevel,use,no,not_false_eq_true,and_self]
        exact .cons (by simp [target,decode,a,b]) (ih _ t)
  | case4 i j rest fail ih =>
    cases g with
    | cons a t =>
      cases t with
      | cons b t =>
        rename_i y tailS
        rename_i x
        have no : ¬(x∈S ∧ y∉S) := by
          intro h
          have pi := (test _ _ a).mpr h.1
          have pj : side j=false := by cases e : side j <;> simp_all only [Bool.true_eq_false];exact h.2 ((test _ _ b).mp e)
          exact fail (by simp [pi,pj])
        simp only [halfItems,fail,ite_false,halfLevel,no]
        exact .cons a (ih _ (.cons b t))
private theorem rows_length (ids : List ℕ) : (rows ids).length ≤ ids.length := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    cases hr : rows xs with
    | nil => simp [rows,hr]
    | cons rr rs =>
      obtain ⟨y,n⟩ := rr
      rw [hr] at ih
      simp only [rows,hr]
      split <;> simp only [List.length_cons] at * <;> omega
private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem rowKeys (xs : List ℕ) {y n} (mem : (y,n)∈rows xs) : y∈xs ∧ n≤xs.length := by
  induction xs generalizing y n with
  | nil => simp [rows] at mem
  | cons h xs ih =>
    cases prev : rows xs with
    | nil =>
      simp only [rows,prev,List.mem_singleton,Prod.mk.injEq] at mem
      obtain ⟨rfl,rfl⟩:=mem;simp
    | cons rr rs =>
      obtain ⟨z,k⟩:=rr
      have front := ih (y:=z) (n:=k) (by rw [prev];simp)
      by_cases eq : h=z
      · simp only [rows,prev,if_pos eq,List.mem_cons,Prod.mk.injEq] at mem
        rcases mem with ⟨rfl,rfl⟩|tail
        · exact ⟨by simp,by simp;omega⟩
        · have rest := ih (y:=y) (n:=n) (by rw [prev];exact List.mem_cons_of_mem _ tail)
          exact ⟨List.mem_cons_of_mem _ rest.1,by simp;omega⟩
      · simp only [rows,prev,if_neg eq,List.mem_cons,Prod.mk.injEq] at mem
        rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|tail
        · exact ⟨by simp,by simp⟩
        · exact ⟨List.mem_cons_of_mem _ front.1,by simp;omega⟩
        · have rest := ih (y:=y) (n:=n) (by rw [prev];exact List.mem_cons_of_mem _ tail)
          exact ⟨List.mem_cons_of_mem _ rest.1,by simp;omega⟩

private theorem goodItems (B : ℕ) (mode : Pass) (side : ℕ→Bool) (xs : List ℕ) (big : 2<B) (len : xs.length<B)
    (small : ∀j∈xs,j<B) : (items mode side xs).length≤xs.length ∧ ∀x∈items mode side xs,ready B x := by
  cases mode with
  | runs =>
    refine ⟨by simpa [items,runItems] using rows_length xs,?_⟩
    intro x h
    obtain ⟨⟨y,n⟩,mem,rfl⟩:=List.mem_map.mp (show x∈(rows xs).map (fun r => Item.make (.power r.1 r.2)) from h)
    have ok:=rowKeys xs mem
    exact ⟨by change 1<B;omega,small y ok.1,by change n<B;omega⟩
  | pairs =>
    refine ⟨half_length side xs,?_⟩
    change ∀x∈halfItems side xs,ready B x
    clear len
    induction xs using halfItems.induct side with
    | case1 => simp [halfItems]
    | case2 x => simpa [halfItems,ready] using (small x (by simp))
    | case3 x y xs hit ih =>
      rw [halfItems,if_pos hit];intro e mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨big,small x (by simp),small y (by simp)⟩
      · exact ih (fun z hz => small z (by simp [hz])) e rest
    | case4 x y xs no ih =>
      rw [halfItems,if_neg no];intro e mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact small x (by simp)
      · exact ih (fun z hz => small z (List.mem_cons_of_mem _ hz)) e rest

private theorem spanOf (L : List ParseSymbol) (width : ℕ→ℕ) (widths : ∀ i a,L[i]?=some a → width i=a.spell.length)
    (x : Item) (sym : ParseSymbol) (g : target L x=some sym) : (descriptor width x)[4]! = sym.spell.length := by
  cases x with
  | keep i => exact widths i sym g
  | make k =>
    cases k with
    | letter i =>
      change some (ParseSymbol.letter i)=some sym at g;obtain rfl:=Option.some.inj g;rfl
    | power i n =>
      cases h : L[i]? with
      | none => simp [target,decode,h] at g
      | some a =>
        simp only [target,decode,h,Option.map_some,Option.some.injEq] at g
        subst sym;change n*width i=(List.replicate n a.spell).flatten.length
        simp [widths i a h,List.length_flatten]
    | pair i j =>
      cases a : L[i]? <;> cases b : L[j]? <;> simp [target,decode,a,b] at g
      subst sym;simp [descriptor,ParseSymbol.spell,widths i _ a,widths j _ b]

private theorem charges {n m} (h : n ≤ m) : wordCharge n≤wordCharge m ∧ stepCharge n ≤ stepCharge m := by
  have lg : logBound n≤logBound m := Nat.add_le_add_right (Nat.log_mono_right (show n+2 ≤ m+2 by omega) : Nat.log 2 (n+2)≤_) 1
  have sq:=Nat.pow_le_pow_left lg 2;unfold wordCharge stepCharge;omega
private theorem meaning (t : Table) (L ss : List ParseSymbol) (model : models t L) (xs : List ℕ) (rel : spells L xs ss)
    (w : ℕ→ℕ) (widths : ∀ i a,L[i]?=some a → w i=a.spell.length) (side : ℕ→Bool) (S : Finset ParseSymbol)
    (mode : Pass) (test : mode=Pass.pairs → ∀ i a,L[i]?=some a → (side i=true ↔ a∈S)) :
    let rs:=items mode side xs
    (∃ L', L <+: L' ∧ models (pack t rs).2 L' ∧ spells L' (pack t rs).1 (symbols mode S ss) ∧ L'.length≤L.length+xs.length) ∧
    spans w rs (symbols mode S ss) := by
  have num:=interned_numeric_recompression t L model xs ss rel
  cases mode with
  | runs =>
    refine ⟨num.1,?_⟩
    exact (run_items L model.2.1 xs ss rel).imp (fun {x a} h => spanOf L w widths x a h)
  | pairs =>
    refine ⟨num.2 side S (test rfl),?_⟩
    exact (half_items L side S (test rfl) xs ss rel).imp (fun {x a} h => spanOf L w widths x a h)

private theorem frontSize (k : ℕ) (ls : List Row) : (front k ls).length=ls.length := by cases ls <;> rfl
private theorem backSize (k : ℕ) (ls : List Row) : (back k ls).length=ls.length := by
  induction ls with
  | nil => rfl
  | cons p ls ih => cases ls with | nil => rfl | cons a t => exact congrArg (·+1) ih
private theorem rowSums (width : ℕ → ℕ) (xs : List ℕ) :
    ((rows xs).map Prod.snd).sum=xs.length ∧ ((rows xs).map (fun r => r.2*width r.1)).sum=NativeNumericFormation.mass width xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases prev : rows xs with
    | nil =>
      simp only [prev,List.map_nil,List.sum_nil] at ih
      simp only [rows,prev,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,NativeNumericFormation.mass] at *
      omega
    | cons h tail =>
      obtain ⟨y,n⟩:=h
      simp only [prev,List.map_cons,List.sum_cons] at ih
      change n+_=xs.length ∧ n*width y+_=NativeNumericFormation.mass width xs at ih
      change _=_ ∧ _=width x+NativeNumericFormation.mass width xs
      by_cases eq : x=y
      · subst y;simp only [rows,prev,ite_true,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,List.length_cons];omega
      · simp only [rows,prev,if_neg eq,List.map_cons,List.sum_cons,Nat.one_mul,List.length_cons];omega

private theorem edgeMem (a : Edge) (x : ℕ) : x∈full a ↔ x∈one a := by
  cases a with | none => simp [full,one] | some q => obtain ⟨y,k⟩:=q;simp [full,one]
private theorem represented (a b : Edge) (xs : List ℕ) (x : ℕ) : x∈expanded a b xs ↔ x∈narrow a b xs := by
  simp [expanded,narrow,edgeMem]
private theorem extraLen (a : Edge) : extra a≤(full a).length := by
  cases a with | none => rfl | some q => obtain ⟨x,n⟩:=q;simp [extra,full]
private theorem rowBound (a b : Edge) (xs : List ℕ) :
    (runItems (expanded a b xs)).length=(runItems (narrow a b xs)).length := by
  simp only [runItems,List.length_map,native_compressed_run_boundaries.2,backSize,frontSize]
private theorem shapeBound {B} (mode : Pass) (a b : Edge) (xs : List ℕ) (side : ℕ→Bool) (large : 2<B)
    (size : (narrow a b xs).length<B) (small : ∀j∈narrow a b xs,j<B) :
    (items mode side (logical mode a b xs)).length≤(narrow a b xs).length := by
  cases mode with
  | runs => change (runItems (expanded a b xs)).length≤_;rw [rowBound];exact (goodItems B .runs side _ large size small).1
  | pairs => exact (goodItems B .pairs side _ large size small).1
private theorem missingBoth (a b : Edge) (xs : List ℕ) (eq : rows (narrow a b xs)=[]) : extra a=0 ∧ extra b=0 := by
  have n:=(rowSums (fun _=>0) (narrow a b xs)).1
  rw [eq] at n
  have empty : narrow a b xs=[] := List.length_eq_zero_iff.mp n.symm
  cases a <;> cases b <;> simp [narrow,one,extra] at empty ⊢
private theorem widthMember (w : ℕ→ℕ) (xs : List ℕ) {j : ℕ} (hj : j∈xs) : w j ≤ NativeNumericFormation.mass w xs := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    change w j≤w a+NativeNumericFormation.mass w xs
    rcases List.mem_cons.mp hj with rfl|h;omega
    exact (ih h).trans (by omega)
private theorem packBound (t : Table) (xs : List Item) (good : valid t) : count (pack t xs).2≤count t+xs.length := by
  induction xs generalizing t with
  | nil => simp [pack]
  | cons x xs ih =>
    cases x with
    | keep id => have h:=ih t good;change count (pack t xs).2≤_;simp;omega
    | make k =>
      obtain ⟨g,_,_,_,pop,_⟩:=ordered_signature_name_interning t k good
      have h:=ih (intern t k).2 g
      change count (pack (intern t k).2 xs).2≤_;simp;omega
private theorem optSame {B R top} (x : Table) (s d : NatState) (p : optionPlaced B R top s 50 x)
    (mem : d.mem 50=s.mem 50) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) :
    SignatureProvenance.optional d 50 x=SignatureProvenance.optional s 50 x := by
  cases x with
  | none => rfl
  | some t => change SignatureProvenance.roots _ (d.mem 50) _=SignatureProvenance.roots _ (s.mem 50) _;rw [mem];exact PatchArena.rootsSame _ p heap
private theorem patchRoom (mode : Pass) : (NativePatchEmission.program mode).room := by
  cases mode with
  | runs => exact ⟨native_numeric_parse_formation.2 _,native_compressed_run_boundaries.1.2,⟨by decide,by decide⟩,native_numeric_batch_intern.2⟩
  | pairs => exact native_interned_parse_pass.1.2 _
private theorem patchKernel : NativePatchEmissionSpec := by
  refine ⟨?_,patchRoom⟩
  intro R B top src last w side mode a b xs t s m N pre good
  obtain ⟨before,whenRun⟩:=pre
  cases mode with
  | pairs =>
    obtain ⟨n,k,d,nt,kt,tr,rest⟩:=native_interned_parse_pass.1.1 R B top src last w side .pairs (narrow a b xs) t s before good
    change n≤work N m at nt
    exact ⟨n,k,d,nt.trans (by omega),kt,tr,rest⟩
  | runs =>
    obtain ⟨safe,bf,bigB,lenB,small,raw,ncap,lo,space,sep,cap,radix,free,base,cur,endpoint,end',old,input⟩:=before
    obtain ⟨fullLen,fullRaw,exL,exR⟩:=whenRun rfl
    let ids:=narrow a b xs
    let wide:=expanded a b xs
    let rs:=rows ids
    let rows':=runItems wide
    change top+wordCharge N*m<src at space
    change src+9*m≤last at sep
    have sameLen : rows'.length=(runItems ids).length := rowBound a b xs
    have len : rows'.length ≤ m := sameLen.le.trans (goodItems B .runs side ids bigB lenB small).1
    have oldLen : rs.length=(runItems ids).length := by simp [rs,runItems]
    have keys : ∀x∈rows',ready B x := (goodItems B .runs side wide bigB fullLen
      (fun z hz => small z ((represented a b xs z).mp hz))).2
    obtain ⟨n,u,nt,form,ui,uo,_,size,records,uf⟩:=native_numeric_parse_formation.1 .runs R src last w side ids s (by omega) sep cap raw
      (fun x hx => (small x hx).trans bf) base cur endpoint end' input
    change u.mem 59+6*(runItems ids).length=last at size
    let q:=u.mem 59
    have room : src+3*m≤q := by dsimp [q];omega
    have lim : top+wordCharge N*m<q := by omega
    have u60 := (uf 60 (by decide) (by decide) (Or.inl (by change 60<q;omega))).trans end'
    have u62 := (uf 62 (by decide) (by decide) (Or.inl (by change 62<q;omega))).trans exL
    have u63 := (uf 63 (by decide) (by decide) (Or.inl (by change 63<q;omega))).trans exR
    have exactRows : rows wide=back (extra b) (front (extra a) rs) := native_compressed_run_boundaries.2 a b xs
    have sums:=rowSums w wide
    have popR : population (back (extra b) (front (extra a) rs))<R := by
      rw [←exactRows];exact sums.1.trans_lt (fullLen.trans bf)
    have rawR : NativeRunBoundaries.mass w (back (extra b) (front (extra a) rs))<R := by
      rw [←exactRows];exact sums.2.trans_lt fullRaw
    have totalLen : (full a).length+xs.length+(full b).length<B := by simpa [expanded,Nat.add_assoc] using fullLen
    have smallL := extraLen a;have smallR:=extraLen b
    obtain ⟨k,v,kt,fix,vi,vo,rec,vf⟩:=native_compressed_run_boundaries.1.1 R q (extra a) (extra b) w rs u (by omega)
      (by dsimp [q];omega) (by omega) (by omega) (missingBoth a b xs) (fun z hz => (widthMember w ids (rowKeys ids hz).1).trans_lt raw)
      popR rawR rfl (u60.trans (by dsimp [q];omega)) u62 u63 records
    let g:=v.put 61 q
    have gf {j : ℕ} (hj : j≠61) : g.mem j=v.mem j := by simp [g,NatState.put,Function.update_of_ne hj]
    have hfr {j : ℕ} (j57 : j≠57) (j59 : j≠59) (j61 : j≠61) (range : j<q ∨ last≤j) : g.mem j=s.mem j :=
      (gf j61).trans ((vf j j57 (by dsimp [q] at *;omega)).trans (uf j j57 j59 range))
    have v59 : v.mem 59=q := vf 59 (by decide) (Or.inl (by omega))
    have g61 : g.mem 61=q := by simp [g,NatState.put]
    have save : BEval R (.set 61 (reg 59)) v 1 g := by
      change BEval _ _ _ _ (v.put 61 q);rw [←v59];exact .set ⟨Or.inl (by decide),by dsimp [q] at *;omega⟩
    have gr : optionPlaced B R top g 50 t := optTransport _ s g 50 50 old le_rfl (hfr (by decide) (by decide) (by decide) (Or.inl (by omega)))
      (fun j hj lt => hfr (by omega) (by omega) (by omega) (Or.inl (by omega)))
    have data : wordsAt g.mem q (NativeNumericFormation.records w rows') := by
      change wordsAt _ _ (NativeNumericFormation.records w (payload (rows wide)));rw [exactRows]
      exact arrChange rec (fun j hj _ => gf (by omega))
    have mono:=charges (show count t+rows'.length≤N by dsimp [N];omega)
    have wc := Nat.mul_le_mul mono.1 len
    have sc := Nat.mul_le_mul mono.2 len
    have size' : q+6*rows'.length=last := by dsimp [q];omega
    obtain ⟨j,words,d,jt,wt,fill,di,do',d6,d59,dr,dg,done,df⟩:=native_numeric_batch_intern.1 R B top q w t rows' g safe bf lo
      (by omega) (by omega) (by dsimp [N,m,ids] at *;omega) good keys
      ((hfr (by decide : 1≠57) (by decide) (by decide) (Or.inl (by omega))).trans radix)
      ((hfr (by decide : 6≠57) (by decide) (by decide) (Or.inl (by omega))).trans free)
      ((gf (by decide : 59≠61)).trans v59) ((hfr (by decide : 60≠57) (by decide) (by decide) (Or.inl (by omega))).trans (end'.trans size'.symm)) gr data
    have d61 := (df 61 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans g61
    have workEq : work N m=stepCharge N*m+16*m+3 := by simp [work,Nat.add_mul]
    change n≤16*m+1 at nt
    refine ⟨_,words,d,by omega,wt.trans wc,.seq form (.seq fix (.seq save fill)),di.trans (vi.trans ui),do'.trans (vo.trans uo),?_,dg,?_⟩
    · exact ⟨d6,d59.trans size',by rw [d61];exact size',dr,by rwa [d61]⟩
    · intro z nr range outside;rw [d61] at outside
      have ns : z≠57 ∧ z≠61 ∧ z∉fillRegs := by simpa [registers] using nr
      have n59 : z≠59 := by intro e;subst z;exact ns.2.2 (by decide)
      exact (df z ns.2.2 range (by omega)).trans (hfr ns.1 n59 ns.2.1 outside)
private theorem kernelOrigin (R B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge) (xs : List ℕ) (t : Table) (s : NatState)
    (pre : NativePatchEmission.Input R B top src last w side mode a b xs t s) (good : valid t) :
    let m:=(narrow a b xs).length
    let N:=count t+m
    ∃ (cost words : ℕ) (d : NatState),cost≤work N m+7 ∧ words≤wordCharge N*m ∧ BEval R (NativePatchEmission.program mode) s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ After R B top last w side mode (logical mode a b xs) t words d ∧
      valid (pack t (items mode side (logical mode a b xs))).2 ∧
      (∀j,j∈SignatureProvenance.optional d 50 (pack t (items mode side (logical mode a b xs))).2 → j<top → j∈SignatureProvenance.optional s 50 t) ∧
      ∀j,j∉NativeInternedParsePass.registers → (j<top ∨ top+words≤j) → (j<d.mem 61 ∨ last≤j) → d.mem j=s.mem j := by
  intro m N
  obtain ⟨before,whenRun⟩:=pre
  cases mode with
  | pairs =>
    obtain ⟨n,k,d,nt,kt,tr,rest⟩:=native_run_parse_pass_with_source_provenance.1.1 R B top src last w side .pairs (narrow a b xs) t s before good
    change n≤work N m at nt
    exact ⟨n,k,d,nt.trans (by omega),kt,tr,rest⟩
  | runs =>
    obtain ⟨safe,bf,bigB,lenB,small,raw,ncap,lo,space,sep,cap,radix,free,base,cur,endpoint,end',old,input⟩:=before
    obtain ⟨fullLen,fullRaw,exL,exR⟩:=whenRun rfl
    let ids:=narrow a b xs
    let wide:=expanded a b xs
    let rs:=rows ids
    let rows':=runItems wide
    change top+wordCharge N*m<src at space
    change src+9*m≤last at sep
    have sameLen : rows'.length=(runItems ids).length := rowBound a b xs
    have len : rows'.length ≤ m := sameLen.le.trans (goodItems B .runs side ids bigB lenB small).1
    have oldLen : rs.length=(runItems ids).length := by simp [rs,runItems]
    have keys : ∀x∈rows',ready B x := (goodItems B .runs side wide bigB fullLen
      (fun z hz => small z ((represented a b xs z).mp hz))).2
    obtain ⟨n,u,nt,form,ui,uo,_,size,records,uf⟩:=native_numeric_parse_formation.1 .runs R src last w side ids s (by omega) sep cap raw
      (fun x hx => (small x hx).trans bf) base cur endpoint end' input
    change u.mem 59+6*(runItems ids).length=last at size
    let q:=u.mem 59
    have room : src+3*m≤q := by dsimp [q];omega
    have lim : top+wordCharge N*m<q := by omega
    have u60 := (uf 60 (by decide) (by decide) (Or.inl (by change 60<q;omega))).trans end'
    have u62 := (uf 62 (by decide) (by decide) (Or.inl (by change 62<q;omega))).trans exL
    have u63 := (uf 63 (by decide) (by decide) (Or.inl (by change 63<q;omega))).trans exR
    have exactRows : rows wide=back (extra b) (front (extra a) rs) := native_compressed_run_boundaries.2 a b xs
    have sums:=rowSums w wide
    have popR : population (back (extra b) (front (extra a) rs))<R := by
      rw [←exactRows];exact sums.1.trans_lt (fullLen.trans bf)
    have rawR : NativeRunBoundaries.mass w (back (extra b) (front (extra a) rs))<R := by
      rw [←exactRows];exact sums.2.trans_lt fullRaw
    have totalLen : (full a).length+xs.length+(full b).length<B := by simpa [expanded,Nat.add_assoc] using fullLen
    have smallL := extraLen a;have smallR:=extraLen b
    obtain ⟨k,v,kt,fix,vi,vo,rec,vf⟩:=native_compressed_run_boundaries.1.1 R q (extra a) (extra b) w rs u (by omega)
      (by dsimp [q];omega) (by omega) (by omega) (missingBoth a b xs) (fun z hz => (widthMember w ids (rowKeys ids hz).1).trans_lt raw)
      popR rawR rfl (u60.trans (by dsimp [q];omega)) u62 u63 records
    let g:=v.put 61 q
    have gf {j : ℕ} (hj : j≠61) : g.mem j=v.mem j := by simp [g,NatState.put,Function.update_of_ne hj]
    have hfr {j : ℕ} (j57 : j≠57) (j59 : j≠59) (j61 : j≠61) (range : j<q ∨ last≤j) : g.mem j=s.mem j :=
      (gf j61).trans ((vf j j57 (by dsimp [q] at *;omega)).trans (uf j j57 j59 range))
    have v59 : v.mem 59=q := vf 59 (by decide) (Or.inl (by omega))
    have g61 : g.mem 61=q := by simp [g,NatState.put]
    have save : BEval R (.set 61 (reg 59)) v 1 g := by
      change BEval _ _ _ _ (v.put 61 q);rw [←v59];exact .set ⟨Or.inl (by decide),by dsimp [q] at *;omega⟩
    have gr : optionPlaced B R top g 50 t := optTransport _ s g 50 50 old le_rfl (hfr (by decide) (by decide) (by decide) (Or.inl (by omega)))
      (fun j hj lt => hfr (by omega) (by omega) (by omega) (Or.inl (by omega)))
    have data : wordsAt g.mem q (NativeNumericFormation.records w rows') := by
      change wordsAt _ _ (NativeNumericFormation.records w (payload (rows wide)));rw [exactRows]
      exact arrChange rec (fun j hj _ => gf (by omega))
    have mono:=charges (show count t+rows'.length≤N by dsimp [N];omega)
    have wc := Nat.mul_le_mul mono.1 len
    have sc := Nat.mul_le_mul mono.2 len
    have size' : q+6*rows'.length=last := by dsimp [q];omega
    obtain ⟨j,words,d,jt,wt,fill,di,do',d6,d59,dr,dg,done,org,df⟩:=native_intern_numeric_batch_with_source_provenance.1 R B top q w t rows' g safe bf lo
      (by omega) (by omega) (by dsimp [N,m,ids] at *;omega) good keys
      ((hfr (by decide : 1≠57) (by decide) (by decide) (Or.inl (by omega))).trans radix)
      ((hfr (by decide : 6≠57) (by decide) (by decide) (Or.inl (by omega))).trans free)
      ((gf (by decide : 59≠61)).trans v59) ((hfr (by decide : 60≠57) (by decide) (by decide) (Or.inl (by omega))).trans (end'.trans size'.symm)) gr data
    have d61 := (df 61 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans g61
    have workEq : work N m=stepCharge N*m+16*m+3 := by simp [work,Nat.add_mul]
    change n≤16*m+1 at nt
    refine ⟨_,words,d,by omega,wt.trans wc,.seq form (.seq fix (.seq save fill)),di.trans (vi.trans ui),do'.trans (vo.trans uo),?_,dg,?_,?_⟩
    · exact ⟨d6,d59.trans size',by rw [d61];exact size',dr,by rwa [d61]⟩
    · intro z hz lt
      have hs:=org z hz lt
      rwa [optSame t s g old (hfr (by decide) (by decide) (by decide) (Or.inl (by omega)))
        (fun j hj lt => hfr (by omega) (by omega) (by omega) (Or.inl (by omega)))] at hs
    · intro z nr range outside;rw [d61] at outside
      have ns : z≠57 ∧ z≠61 ∧ z∉fillRegs := by simpa [registers] using nr
      have n59 : z≠59 := by intro e;subst z;exact ns.2.2 (by decide)
      exact (df z ns.2.2 range (by omega)).trans (hfr ns.1 n59 ns.2.1 outside)
private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

private theorem edge_rows (r : Option FragmentRow) (pos : ∀ a∈r, 0<a.2) : parseRuns (rowTokens r)=r.toList := by
  cases r with
  | none => rfl
  | some a =>
    have h := pos a rfl
    cases a with
    | mk x n => cases n with
      | zero => contradiction
      | succ n => exact rep_rows x n
private def inputs (mode : Pass) (left right : Option FragmentRow) (ss : List ParseSymbol) :=
  match mode with
  | .runs => rowTokens left++ss++rowTokens right
  | .pairs => left.toList.map Prod.fst++ss++right.toList.map Prod.fst
private theorem edgeRelation (L : List ParseSymbol) (e : Edge) (r : Option FragmentRow) (h : edgeMatches L e r) :
    spells L (one e) (r.toList.map Prod.fst) ∧ spells L (full e) (rowTokens r) ∧ (∀p∈r,0<p.2) := by
  cases e with
  | none => cases r with | none => exact ⟨.nil,.nil,by simp⟩ | some x => cases x;contradiction
  | some p =>
    obtain ⟨id,n⟩:=p
    cases r with
    | none => contradiction
    | some a =>
      obtain ⟨x,k⟩:=a
      obtain ⟨eq,sz⟩:=h
      subst k
      have reps (k : ℕ) : spells L (List.replicate k id) (List.replicate k x) := by
        induction k with | zero => exact .nil | succ k ih => rw [List.replicate_succ,List.replicate_succ];exact .cons eq ih
      exact ⟨.cons eq .nil,by simpa [full,rowTokens] using reps (n+1),by intro q mem;obtain rfl:=Option.mem_some_iff.mp mem;simp⟩
private theorem canonical (mode : Pass) (S : Finset ParseSymbol) (l r : Option FragmentRow) (ss : List ParseSymbol)
    (lp : ∀p∈l,0<p.2) (rp : ∀p∈r,0<p.2) :
    symbols mode S (inputs mode l r ss)=LocalParseSplice.emit (op mode S) l r ss := by
  cases mode with
  | pairs => rfl
  | runs =>
    have join (a b : List ParseSymbol) : LocalParseSplice.mergeRuns (parseRuns a) (parseRuns b)=parseRuns (a++b) :=
      recompression_boundary_join.1 a b
    change (parseRuns ((rowTokens l++ss)++rowTokens r)).map _=(LocalParseSplice.mergeRuns (LocalParseSplice.mergeRuns l.toList (parseRuns ss)) r.toList).map _
    rw [←edge_rows l lp,←edge_rows r rp,join,join]
private theorem concatIDs {L a b p q} (h : spells L a p) (g : spells L b q) : spells L (a++b) (p++q) := by
  induction h with | nil => exact g | cons v _ ih => exact .cons v ih
private theorem logicalSpells {mode : Pass} {L ss : List ParseSymbol} {l r : Option FragmentRow} {a b : Edge} {xs : List ℕ}
    (la : edgeMatches L a l) (rb : edgeMatches L b r) (ids : spells L xs ss) :
    spells L (logical mode a b xs) (inputs mode l r ss) := by
  obtain ⟨shortA,longA,_⟩:=edgeRelation L a l la
  obtain ⟨shortB,longB,_⟩:=edgeRelation L b r rb
  cases mode with | runs => exact concatIDs (concatIDs longA ids) longB | pairs => exact concatIDs (concatIDs shortA ids) shortB

open DynBrooks

theorem solution : NativePatchEmissionOrigin.Spec := by
  intro σ bits B top src last w side mode a b xs t L ss left right S P ω pc c cmd wide entry code input model rel l r widths test rs m N
  obtain ⟨k,words,d,kt,wt,act,di,do',after,_,org,frame⟩:=kernelOrigin (cap σ) B top src last w side mode a b xs t (observe c) input model.1
  obtain ⟨d6,d59,d61,root,fields⟩:=after
  have start : Matches (observe c) (view c) := ⟨fun _ _ => rfl,rfl,rfl⟩
  obtain ⟨j,jt,exit,aligned,inside,coins⟩:=native_command_link cmd (patchKernel.2 mode) σ bits wide (observe c) d k act P ω pc c entry code start
  let out:=run P ω c j
  have rg (i : ℕ) (h : i<64) : (out.mem i).toNat=d.mem i := aligned.mem i (Or.inl h)
  have built:=logicalSpells (mode:=mode) l r rel
  obtain ⟨⟨L',pre,valid',spelled,_⟩,rawWidths⟩:=meaning t L (inputs mode left right ss) model (logical mode a b xs) built w widths side S mode test
  have real:=canonical mode S left right ss (edgeRelation L a left l).2.2 (edgeRelation L b right r).2.2
  rw [real] at spelled rawWidths
  obtain ⟨before,_⟩:=input
  obtain ⟨_,_,bigB,lenB,small,_,_,lo,room,cap,_⟩:=before
  have nl:=shapeBound mode a b xs side bigB lenB small
  have low : 128 ≤ d.mem 61 := by omega
  have ptr:= rg 61 (by decide)
  have lim : L'.length≤L.length+(narrow a b xs).length := by
    have oldSize:=model.2.2.1;have newSize:=valid'.2.2.1;have pop:=packBound t rs model.1
    change rs.length≤(narrow a b xs).length at nl
    change L'.length=count (pack t rs).2 at newSize;omega
  refine ⟨j,words,L',jt.trans (Nat.mul_le_mul_left _ kt),wt,exit,?_,pre,valid',spelled,lim,rawWidths,aligned.input.trans di,aligned.output.trans do',?_,?_,inside,coins⟩
  · refine ⟨(rg 6 (by decide)).trans d6,(rg 59 (by decide)).trans d59,?_,
      optTransport _ d (observe out) 50 50 root le_rfl (rg 50 (by decide)) (fun h hh _ => aligned.mem h (Or.inr hh)),?_⟩
    · change (out.mem 61).toNat+6*rs.length=last;rwa [ptr]
    · change wordsAt (observe out).mem ((out.mem 61).toNat) _;rw [ptr]
      exact arrChange fields (fun h hh _ => aligned.mem h (Or.inr (by omega)))
  · intro z hz lt
    rw [optSame _ d (observe out) root (rg 50 (by decide)) (fun h hh _ => aligned.mem h (Or.inr hh))] at hz
    exact org z hz lt
  · intro h ext nr ar fr
    apply BitVec.eq_of_toNat_eq
    exact (aligned.mem h ext).trans (frame h nr ar (by change h<(out.mem 61).toNat ∨ last≤h at fr;rwa [ptr] at fr))
