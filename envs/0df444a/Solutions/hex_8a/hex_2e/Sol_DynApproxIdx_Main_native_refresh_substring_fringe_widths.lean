-- Prove2me | solution 1 for DynApproxIdx.Main.native_refresh_substring_fringe_widths
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:47:00.188793+00:00
-- url     : https://prove2.me/submissions/f1af24e2-41bc-496b-b520-a5be332fb591

import Definitions.hex_dd.hex_07.Def_DynApproxIdx_Main_NativeRefreshFringeWidths
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass RangeTree.RAM SignatureArena OrderedNameTable NativeOrderedLookup NativeFringeLayerController NativeRefreshFringeWidths NativeSubstringArmExecution SubstringFringeView
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1600000
private def Value (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s : NatState) (r : ℕ) {x : ℕ} (small : r<64) (is : s.mem r=x) (ok : x<R) : Value R s (reg r) x :=
  ⟨is,Or.inl small,is ▸ ok⟩
private theorem lit {R x} (s : NatState) (small : x<R) : Value R s (.lit x) x := ⟨rfl,small⟩
private theorem minus {R s e f x y} (a : Value R s e x) (b : Value R s f y) : Value R s (e-f) (x-y) :=
  ⟨by change e.eval s.mem-f.eval s.mem=x-y;rw [a.1,b.1],a.2,b.2⟩
private theorem vc {R} (s : NatState) (r off p v : ℕ) (sr : r<64) (pr : s.mem r=p)
    (lo : 128 ≤ p) (cap : p+off<R) (val : s.mem (p+off)=v) (small : v<R) : Value R s (cell r off) v := by
  refine ⟨by change s.mem (s.mem r+off)=v;rwa [pr],⟨(vr s r sr pr (by omega)).2,by change off<R;omega⟩,Or.inr ?_,?_⟩
  · change 128 ≤ s.mem r+off;omega
  · change s.mem (s.mem r+off)<R;rw [pr,val];exact small
private theorem setV {R s e v} (r : ℕ) (ok : Value R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←ok.1];exact .set ok.2
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


open NativeSubstringPassInput NativeSubstringCompression NativeSubstringLayerSplit NativeSubstringArmExecution NativeFragmentEndpoint NativeFragmentSplit

open NativeSubstringJobPair NativeWeightedRunFormation
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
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

private theorem namedLen (w : ℕ→ℕ) (t : Table) (rs : List Item) : (named w t rs).length=6*rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    let p:=NumericParsePass.put t x
    change (filled w x p.1++named w p.2 xs).length=6*(xs.length+1)
    have len : (filled w x p.1).length=6 := by cases x with | keep=>rfl | make k=>cases k <;>rfl
    rw [List.length_append,len,ih];omega

private def Ids (t : Table) (rs : List Item) := (pack t rs).1
private def Install (wb : ℕ) (L : List ParseSymbol) (ids : List ℕ) (s : NatState) :=
  ∀i∈ids,s.mem (wb+i)=NativePatchRelay.spelling L i
private def Keeps (wb : ℕ) (ids : List ℕ) (s d : NatState) :=
  ∀i,i∉NativeRefreshFringeWidths.touched → (∀j∈ids,i≠wb+j) → d.mem i=s.mem i
private theorem scanRows {R wb : ℕ} (width : ℕ→ℕ) (t : Table) (rs : List Item) (ss L : List ParseSymbol) (p : ℕ) (s : NatState)
    (lo : 128 ≤ wb) (wc : wb+L.length<R) (low : 128 ≤ p) (pc : p+6*rs.length<R) (sep : separate p (6*rs.length) wb L.length)
    (rel : spells L (Ids t rs) ss) (wds : spans width rs ss) (fits : ∀x∈ss,x.spell.length<R)
    (buf : wordsAt s.mem p (named width t rs)) (r47 : s.mem 47=wb) (r59 : s.mem 59=p) (r60 : s.mem 60=p+6*rs.length) :
    ∃ d : NatState,BEval R scan s (3*rs.length+1) d ∧ Install wb L (Ids t rs) d ∧ d.mem 47=wb ∧ d.input=s.input ∧ d.output=s.output ∧ Keeps wb (Ids t rs) s d := by
  induction rs generalizing t ss p s with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at r60 pc ⊢
    exact ⟨s,.stop ⟨(vr s 59 (by decide) r59 pc).2,(vr s 60 (by decide) r60 pc).2⟩ (by change s.mem 60 ≤ s.mem 59;omega),
      (by intro i h;cases h),r47,rfl,rfl,fun _ _ _=>rfl⟩
  | cons a rs ih =>
    let z:=NumericParsePass.put t a
    change List.Forall₂ _ (z.1::Ids z.2 rs) ss at rel
    cases rel with
    | @cons _ x _ xs hx hxrest =>
      cases wds with
      | cons hw wrest =>
        have ib : z.1<L.length := (List.getElem?_eq_some_iff.mp hx).choose
        have fit:=fits x List.mem_cons_self
        have len:(filled width a z.1).length=6 := by cases a with | keep=>rfl | make k=>cases k <;> rfl
        obtain ⟨hd,tl⟩:=arrCat.mp (show wordsAt s.mem p (filled width a z.1++named width z.2 rs) from buf)
        rw [len] at tl
        have fields : s.mem (p+5)=z.1 ∧ s.mem (p+4)=(descriptor width a)[4]! := by
          have atI (i : ℕ) (h:i<6) := hd i (len ▸ h)
          cases a with | keep => exact ⟨atI 5 (by decide),atI 4 (by decide)⟩ | make k => cases k <;> exact ⟨atI 5 (by decide),atI 4 (by decide)⟩
        simp only [List.length_cons] at pc r60 sep ⊢
        have idv:=vc (R:=R) s 59 5 p z.1 (by decide) r59 low (by omega) fields.1 (by omega)
        have raw:=vc (R:=R) s 59 4 p x.spell.length (by decide) r59 low (by omega) (fields.2.trans hw) fit
        let q:=s.put (wb+z.1) x.spell.length
        let u:=q.put 59 (p+6)
        have adr : ((reg 47+cell 59 5):Expr).eval s.mem=wb+z.1 := by change s.mem 47+(cell 59 5).eval s.mem=_;rw [r47,idv.1]
        have store : BEval R (.store (reg 47+cell 59 5) (cell 59 4)) s 1 q := by
          have cmd : BEval R (.store (reg 47+cell 59 5) (cell 59 4)) s 1 _ :=
            .store ⟨(vr s 47 (by decide) r47 (by omega : wb<R)).2,idv.2⟩ (Or.inr (by rw [adr];omega)) raw.2
          simpa only [adr,raw.1,q] using cmd
        have q59 : q.mem 59=p := (putEq _ _ _ _ (by omega)).trans r59
        have bump : BEval R (.set 59 (reg 59+6)) q 1 u := by
          apply setV;exact ⟨by change q.mem 59+6=p+6;rw [q59],(vr q 59 (by decide) q59 (by omega : p<R)).2,by change 6<R;omega⟩
        have keep (i : ℕ) (nr:i≠59) (outside:i≠wb+z.1) : u.mem i=s.mem i := (putEq _ _ _ _ nr).trans (putEq _ _ _ _ outside)
        have tag : u.mem (wb+z.1)=NativePatchRelay.spelling L z.1 := by
          rw [putEq q 59 (p+6) (wb+z.1) (by omega)];simp [q,NatState.put,NativePatchRelay.spelling,hx]
        unfold separate at sep
        obtain ⟨d,tr,installed,d47,di,doo,frame⟩:=ih z.2 xs (p+6) u (by omega) (by omega) (by unfold separate;omega) hxrest wrest
          (fun f h=>fits _ (List.mem_cons_of_mem _ h)) (arrChange tl (fun i near far=>by rw [namedLen] at far;exact keep i (by omega) (by omega)))
          ((keep 47 (by decide) (by omega)).trans r47) (by simp [u,NatState.put]) (by rw [keep 60 (by decide) (by omega),r60];omega)
        have va:=vr s 59 (by decide) r59 (by omega : p<R)
        have vb:=vr s 60 (by decide) r60 pc
        have run : BEval R scan s (3*(rs.length+1)+1) d := by
          rw [show 3*(rs.length+1)+1=1+(1+1)+(3*rs.length+1) by omega]
          exact .more ⟨va.2,vb.2⟩ (by rw [va.1,vb.1];omega) (.seq store bump) tr
        refine ⟨d,run,?_,d47,di,doo,?_⟩
        · intro i hit;change i∈z.1::Ids z.2 rs at hit
          rcases List.mem_cons.mp hit with rfl|later
          · by_cases occurs : z.1∈Ids z.2 rs
            · exact installed _ occurs
            · exact (frame _ (by simp [NativeRefreshFringeWidths.touched];omega) (fun j hj eq=>occurs (by have same : z.1=j := Nat.add_left_cancel eq;rw [same];exact hj))).trans tag
          · exact installed _ later
        · intro i nr other
          have no : i≠59 := by simp [NativeRefreshFringeWidths.touched] at nr;tauto
          exact (frame i nr (fun j hj=>other j (List.mem_cons_of_mem _ hj))).trans (keep i no (other _ List.mem_cons_self))
private theorem keepSame (wb : ℕ) (I : List ℕ) (s d : NatState) (h : ∀i,i∉NativeRefreshFringeWidths.touched → d.mem i=s.mem i) : Keeps wb I s d :=
  fun i nr _=>h i nr
private theorem slabRun {R wb : ℕ} (b : Slab) (ss L : List ParseSymbol) (header slot : ℕ) (s : NatState)
    (lo : 128 ≤ wb) (wc : wb+L.length<R) (lay : NativeRefreshFringeWidths.fits R wb L.length b)
    (hl : 128 ≤ header) (hc:header+(slot+1)<R) (r63:s.mem 63=header) (r47:s.mem 47=wb)
    (start:s.mem (header+slot)=b.start) (len:s.mem (header+(slot+1))=ss.length)
    (stored : b.stored s.mem L ss) (good : ∀x∈ss,x.spell.length<R) :
    ∃ d : NatState,BEval R (runSlab slot) s (3*ss.length+3) d ∧ Install wb L (Ids b.table b.rows) d ∧ d.mem 47=wb ∧ d.input=s.input ∧ d.output=s.output ∧ Keeps wb (Ids b.table b.rows) s d := by
  obtain ⟨low,pc,sep⟩:=lay
  obtain ⟨buf,rel,span⟩:=stored
  have n:=span.length_eq
  let q:=s.put 59 b.start
  let u:=q.put 60 (b.start+6*b.rows.length)
  have cq (i : ℕ) (h:i≠59) : q.mem i=s.mem i := putEq _ _ _ _ h
  have cu (i : ℕ) (h:i≠60) (g:i≠59) : u.mem i=s.mem i := (putEq _ _ _ _ h).trans (cq i g)
  have loadStart:=setV 59 (vc (R:=R) s 63 slot header b.start (by decide) r63 hl (by omega) start (by omega))
  have rawLen:=vc (R:=R) q 63 (slot+1) header ss.length (by decide) ((cq _ (by decide)).trans r63) hl hc ((cq _ (by omega)).trans len) (by omega)
  have q59 : q.mem 59=b.start := by simp [q,NatState.put]
  have setEnd : BEval R (.set 60 (reg 59+6*cell 63 (slot+1))) q 1 u := by
    apply setV
    exact ⟨by change q.mem 59+6*(cell 63 (slot+1)).eval q.mem=_;rw [rawLen.1,q59,n],
      (vr q 59 (by decide) q59 (by omega : b.start<R)).2,by change 6<R;omega,rawLen.2⟩
  obtain ⟨d,tr,ins,d47,di,doo,frame⟩:=scanRows b.width b.table b.rows ss L b.start u lo wc low pc sep rel span good
    (arrChange buf (fun i near _=>cu _ (by omega) (by omega))) ((cu _ (by decide) (by decide)).trans r47)
    ((putEq _ _ _ _ (by decide : 59≠60)).trans q59) (by simp [u,NatState.put])
  refine ⟨d,?_,ins,d47,di,doo,fun i nr other=>(frame i nr other).trans (cu i ?_ ?_)⟩
  · rw [←n,show 3*b.rows.length+3=1+(1+(3*b.rows.length+1)) by omega];exact .seq loadStart (.seq setEnd tr)
  all_goals simp [NativeRefreshFringeWidths.touched] at nr;tauto

private theorem idBound {L ss : List ParseSymbol} {ids : List ℕ} (h : spells L ids ss) (i : ℕ) (hi:i∈ids) : i<L.length := by
  induction h with
  | nil=>cases hi
  | cons hit tail ih=>
    rcases List.mem_cons.mp hi with rfl|later
    · exact (List.getElem?_eq_some_iff.mp hit).choose
    · exact ih later

theorem solution : NativeRefreshFringeWidths.Spec := by
  refine ⟨?_,?_⟩
  · intro R wb top words a v s L t l r outs before lo cap hl hc hdr lfit rfit r63 base fit
    obtain ⟨pre,model,tree,top3,left,right,p9,p10,p7,p8,cover⟩:=outs
    let u:=s.put 47 wb
    have loadWidth:=setV 47 (vc (R:=R) s 63 0 a.header wb (by decide) r63 hl (by omega) (by simpa using base) (by omega))
    have same (i : ℕ) (nr:i≠47) : u.mem i=s.mem i := putEq _ _ _ _ nr
    have u47:u.mem 47=wb:=by simp [u,NatState.put]
    have u63: u.mem 63=a.header := (same _ (by decide)).trans r63
    have transport (b : Slab) (ss : List ParseSymbol) (src dst : NatState) (rel : b.stored src.mem L ss)
        (eq : ∀i,b.start ≤ i → i<b.start+6*b.rows.length → dst.mem i=src.mem i) : b.stored dst.mem L ss :=
      ⟨arrChange rel.1 (fun i low high=>eq i low (by rwa [namedLen] at high)),rel.2⟩
    have leftU:=transport l v.left s u left (fun i near _=>same i (by have :=lfit.1;omega))
    obtain ⟨q,first,ins1,q47,qi,qo,frame1⟩:=slabRun l v.left L a.header 9 u lo cap lfit hl (by omega) u63 u47
      ((same _ (by omega)).trans p9) ((same _ (by omega)).trans p10) leftU (fun x hx=>fit x (List.mem_append_left _ hx))
    have lbound (i : ℕ) (hit:i∈Ids l.table l.rows) := idBound left.2.1 i hit
    have rbound (i : ℕ) (hit:i∈Ids r.table r.rows) := idBound right.2.1 i hit
    have far1 (i : ℕ) (nr:i∉NativeRefreshFringeWidths.touched) (ext:outside wb L.length i) : q.mem i=u.mem i := by
      apply frame1 _ nr;intro j hj;have :=lbound _ hj;unfold outside at ext;omega
    have headQ (k : ℕ) (kf:k<11) : q.mem (a.header+k)=s.mem (a.header+k) := by
      apply (far1 _ (by simp [NativeRefreshFringeWidths.touched];omega) (by unfold separate at hdr;unfold outside;omega)).trans (same _ (by omega))
    have q63 : q.mem 63=a.header := (far1 _ (by decide) (.inl (by omega))).trans u63
    have rightQ:=transport r v.right s q right (fun i near high=>(far1 _ (by have :=rfit.1;simp [NativeRefreshFringeWidths.touched];omega) (by have h:=rfit.2.2;unfold separate at h;unfold outside;omega)).trans (same _ (by have :=rfit.1;omega)))
    obtain ⟨d,second,ins2,_,di,doo,frame2⟩:=slabRun r v.right L a.header 7 q lo cap rfit hl (by omega) q63 q47
      ((headQ 7 (by decide)).trans p7) ((headQ 8 (by decide)).trans p8) rightQ (fun x hx=>fit x (List.mem_append_right _ hx))
    have frame : Keeps wb (Ids l.table l.rows++Ids r.table r.rows) s d := by
      intro i nr other
      have n47:i≠47 := by simp [NativeRefreshFringeWidths.touched] at nr;tauto
      exact (frame2 _ nr (fun j hj=>other _ (List.mem_append_right _ hj))).trans ((frame1 _ nr (fun j hj=>other _ (List.mem_append_left _ hj))).trans (same _ n47))
    have copySlab (b : Slab) (ss : List ParseSymbol) (hfit:NativeRefreshFringeWidths.fits R wb L.length b) (src:b.stored s.mem L ss) : b.stored d.mem L ss := by
      apply transport _ _ _ _ src;intro i near high
      apply frame _ (by have :=hfit.1;simp [NativeRefreshFringeWidths.touched];omega)
      intro j hj
      have h : j<L.length := (List.mem_append.mp hj).elim (lbound _) (rbound _)
      have sp:=hfit.2.2;unfold separate at sp;omega
    refine ⟨d,?_,?_,copySlab l v.left lfit left,copySlab r v.right rfit right,di.trans qi,doo.trans qo,frame⟩
    · rw [show 3*(v.left.length+v.right.length)+7=1+((3*v.left.length+3)+(3*v.right.length+3)) by omega]
      exact .seq loadWidth (.seq first second)
    · intro i x hit
      by_cases last:i∈Ids r.table r.rows
      · simpa [NativePatchRelay.spelling,hit] using ins2 _ last
      have m (j : ℕ) (hj:j∈Ids r.table r.rows) : wb+i≠wb+j := fun eq=>last (Nat.add_left_cancel eq ▸ hj)
      have nr : wb+i∉NativeRefreshFringeWidths.touched := by simp [NativeRefreshFringeWidths.touched];omega
      rw [frame2 _ nr m]
      by_cases first:i∈Ids l.table l.rows
      · simpa [NativePatchRelay.spelling,hit] using ins1 _ first
      have old : i<a.vocab.length := by
        by_contra! newer
        exact (cover i newer (List.getElem?_eq_some_iff.mp hit).choose).elim first last
      obtain ⟨tail,ext⟩:=pre
      have hitOld : a.vocab[i]?=some x := by rw [←ext,List.getElem?_append_left old] at hit;exact hit
      rw [frame1 _ nr (fun j hj eq=>first (Nat.add_left_cancel eq ▸ hj)),same _ (by omega)]
      exact before _ _ hitOld
  · dsimp [NativeRefreshFringeWidths.program,runSlab,scan,NativeRefreshFringeWidths.step,cell,pointer,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide
