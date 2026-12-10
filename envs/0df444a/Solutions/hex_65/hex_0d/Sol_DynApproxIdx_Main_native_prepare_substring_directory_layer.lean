-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_substring_directory_layer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:48:26.194115+00:00
-- url     : https://prove2.me/submissions/fff733a5-9703-4d18-8c3a-449aa7ccbeea

import Definitions.hex_67.hex_ee.Def_DynApproxIdx_Main_NativeFringeDirectory
open DynApproxIdx.Main RangeTree.RAM SignatureArena NativeOrderedLookup NativeFragmentSplit NativeNumericFormation NativeFringeDirectory
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2200000
private def Frozen (s d : NatState) := ∀i,i=23 ∨ 62 ≤ i → d.mem i=s.mem i
private abbrev Assigns := List (ℕ×Expr×ℕ)
private def vals (a : Assigns) (s : NatState) : NatState := a.foldl (fun u x=>u.put x.1 x.2.2) s
private def ops (a : Assigns) := NativeFragmentSplit.assigns (a.map (fun x=>(x.1,x.2.1)))
private def Allowed (R : ℕ) (s : NatState) (a : Assigns) := ∀x∈a,(x.1≠23 ∧ x.1<62) ∧ ∀d:NatState,Frozen s d →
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
    have tail:=ih (fun x inc=>ok x (List.mem_cons_of_mem _ inc)) (d.put h.1 h.2.2) (fun i hi=>(putEq _ _ _ _ (by rcases hi with rfl|hi <;> omega)).trans (same i hi))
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
private theorem cellV {R r p : ℕ} (xs : List ℕ) (s d : NatState) (base : s.mem r=p) (big : 128 ≤ p)
    (tiny : r<64) (high : r=23 ∨ 62≤r) (cap : p+xs.length<R) (words : wordsAt s.mem p xs) (fits : ∀v∈xs,v<R) (keep : Frozen s d)
    (i : ℕ) (ok : i<xs.length) : V R d (cell r i) xs[i]! := by
  have ptr := (keep r high).trans base
  have val := (keep (p+i) (.inr (by omega))).trans (words i ok)
  have f : xs[i]!<R := fits _ (by rw [getElem!_pos xs i ok];exact List.getElem_mem ok)
  have read : (cell r i).eval d.mem=xs[i]! := by simpa [cell,pointer,Expr.eval,Op.nat,ptr] using val
  refine ⟨?_,read⟩
  exact ⟨⟨⟨Or.inl tiny,ptr.trans_lt (by omega)⟩,by change i<R;omega⟩,Or.inr (by change 128 ≤ d.mem r+i;omega),read.trans_lt f⟩
private theorem regVal {R i v : ℕ} (s : NatState) (tiny : i<64) (eq : s.mem i=v) (fit : v<R) : V R s (reg i) v :=
  ⟨⟨Or.inl tiny,eq.trans_lt fit⟩,eq⟩
private theorem storeVal {R ptr off x v : ℕ} (s : NatState) {e : Expr} (whereAt : s.mem 63=ptr) (low : 128 ≤ ptr) (cap : ptr+off<R)
    (value : V R s e v) (addr : x=ptr+off) : BEval R (.store (pointer 63 off) e) s 1 (s.put x v) := by
  have act : BEval R (.store (pointer 63 off) e) s 1 _ :=
    .store ⟨⟨Or.inl (by decide),by omega⟩,by change off<R;omega⟩ (Or.inr (by change 128 ≤ s.mem 63+off;omega)) value.1
  have eq : (pointer 63 off).eval s.mem=x := by simp [pointer,Expr.eval,Op.nat,whereAt,addr]
  rw [←eq,←value.2];exact act
private theorem cell' {R ptr off n r : ℕ} (s : NatState) (pr : s.mem r=ptr) (sm:r<64) (lo:128 ≤ ptr) (cap:ptr+off<R)
    (value:s.mem (ptr+off)=n) (fit:n<R) : V R s (cell r off) n := by
  have eq:(cell r off).eval s.mem=n := by simpa [cell,pointer,Expr.eval,Op.nat,pr] using value
  exact ⟨⟨⟨⟨Or.inl sm,pr.trans_lt (by omega)⟩,by change off<R;omega⟩,Or.inr (by change 128 ≤ s.mem r+off;omega),eq.trans_lt fit⟩,eq⟩

private theorem coord {R off out n : ℕ} (s : NatState) (addr : V R s (cell 63 12) out)
    (lo:128 ≤ out) (cap:out+off<R) (hit:s.mem (out+off)=n) (fit:n<R) : V R s (coordinate off) n := by
  have eq : (coordinate off).eval s.mem=n := by change s.mem ((cell 63 12).eval s.mem+off)=n;rw [addr.2,hit]
  refine ⟨⟨⟨addr.1,by change off<R;omega⟩,Or.inr ?_,eq.trans_lt fit⟩,eq⟩
  change 128 ≤ (cell 63 12).eval s.mem+off;rw [addr.2];omega

private def schedule (r : Row) (out l nl q nr first stop : ℕ) : Assigns :=
  [(16,cell 63 9,l),(17,cell 63 10,nl),(18,cell 63 7,q),(19,cell 63 8,nr),(20,cell 63 12,out),
   (45,coordinate 1,first),(50,coordinate 2,stop),(36,cell 23 1,r.companion),(37,cell 23 2,r.scratch),
   (44,cell 23 3,r.root),(46,cell 23 4,r.count),(24,cell 23 5,r.side),(25,cell 23 6,r.dst),(26,cell 23 7,r.limit)]

private theorem stores {R header side dst last : ℕ} (s : NatState) (lo:128 ≤ header) (cap:header+13<R)
    (p:s.mem 63=header) (a:s.mem 24=side) (b:s.mem 25=dst) (c:s.mem 26=last) (ha:side<R) (hb:dst<R) (hc:last<R) :
    ∃ d : NatState, BEval R setHeader s 3 d ∧ d.mem (header+1)=side ∧ d.mem (header+5)=dst ∧ d.mem (header+6)=last ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀i,i≠header+1 → i≠header+5 → i≠header+6 → d.mem i=s.mem i := by
  let u:=s.put (header+1) side
  let v:=u.put (header+5) dst
  let d:=v.put (header+6) last
  have su (i : ℕ) (h:i≠header+1) : u.mem i=s.mem i := putEq _ _ _ _ h
  have uv (i : ℕ) (h:i≠header+5) : v.mem i=u.mem i := putEq _ _ _ _ h
  have vd (i : ℕ) (h:i≠header+6) : d.mem i=v.mem i := putEq _ _ _ _ h
  have x:=storeVal (off:=1) s p lo (by omega) (regVal s (by decide) a ha) rfl
  have pu: u.mem 63=header := (su _ (by omega)).trans p
  have y:=storeVal (off:=5) u pu lo (by omega) (regVal u (by decide) ((su _ (by omega)).trans b) hb) rfl
  have pv: v.mem 63=header := (uv _ (by omega)).trans pu
  have zv:v.mem 26=last := (uv _ (by omega)).trans ((su _ (by omega)).trans c)
  have z:=storeVal (off:=6) v pv lo (by omega) (regVal v (by decide) zv hc) rfl
  refine ⟨d,.seq x (.seq y z),?_,?_,by simp [d,NatState.put],rfl,rfl,fun i a b c=>(vd i c).trans ((uv i b).trans (su i a))⟩
  · rw [vd _ (by omega),uv _ (by omega)];simp [u,NatState.put]
  · rw [vd _ (by omega)];simp [v,NatState.put]

theorem solution : NativeFringeDirectory.Spec := by
  refine ⟨?_,?_⟩
  · intro R p header ending out r l nl q nr first stop s plo pc hlo hc olo oc p23 p63 he ho hl hnl hq hnr f g arr fits lf nlf qf nrf ff gf
    let a:=schedule r out l nl q nr first stop
    let u:=vals a s
    have readH (d : NatState) (rel : Frozen s d) (off n : ℕ) (lt:off<13) (w:s.mem (header+off)=n) (fit:n<R) : V R d (cell 63 off) n :=
      cell' d ((rel 63 (.inr (by decide))).trans p63) (by decide) hlo (by omega) ((rel _ (.inr (by omega))).trans w) fit
    have readC (d : NatState) (rel : Frozen s d) (off n : ℕ) (lt:off<3) (hit:s.mem (out+off)=n) (fit:n<R) : V R d (coordinate off) n :=
      coord d (readH d rel 12 out (by decide) ho (by omega)) olo (by omega) ((rel _ (.inr (by omega))).trans hit) fit
    have reader (d : NatState) (rel : Frozen s d) (i : ℕ) (h:i<8) :=
      cellV r.words s d p23 plo (by decide) (.inl rfl) pc arr fits rel i (by simpa [Row.words] using h)
    have ok : Allowed R s a := by
      intro x hx
      simp only [a,schedule,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals refine ⟨by dsimp only;decide,?_⟩;intro d rel
      · exact readH d rel 9 l (by decide) hl lf
      · exact readH d rel 10 nl (by decide) hnl nlf
      · exact readH d rel 7 q (by decide) hq qf
      · exact readH d rel 8 nr (by decide) hnr nrf
      · exact readH d rel 12 out (by decide) ho (by omega)
      · exact readC d rel 1 first (by decide) f ff
      · exact readC d rel 2 stop (by decide) g gf
      · exact reader d rel 1 (by decide)
      · exact reader d rel 2 (by decide)
      · exact reader d rel 3 (by decide)
      · exact reader d rel 4 (by decide)
      · exact reader d rel 5 (by decide)
      · exact reader d rel 6 (by decide)
      · exact reader d rel 7 (by decide)
    have tr : BEval R (assigns loads) s 14 u := evalPlan a ok s (fun _ _=>rfl)
    have uniq : (a.map Prod.fst).Nodup := by change ([16,17,18,19,20,45,50,36,37,44,46,24,25,26] : List ℕ).Nodup;decide
    have get {i e n} (hit:(i,e,n)∈a) : u.mem i=n := loaded a s uniq hit
    obtain ⟨ui,uo,remain⟩:=valuesKeep a s
    have keep (i : ℕ) (h : i∉changed) : u.mem i=s.mem i := by
      apply remain i
      intro x hx eq
      apply h
      simp only [changed,List.mem_toFinset]
      simpa only [a,schedule,loads,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] using (List.mem_map.mpr ⟨x,hx,eq⟩ : i∈a.map Prod.fst)
    have um63:= (keep 63 (by decide)).trans p63
    have ulim (i : ℕ) (hi:i<8) : r.words[i]!<R := fits _ (by
      have lt : i<r.words.length := by simpa [Row.words] using hi
      exact (getElem!_pos r.words i lt).symm ▸ List.getElem_mem lt)
    obtain ⟨d,st,side,dst,last,di,doo,frame⟩:=stores u hlo hc um63
      (get (e:=cell 23 5) (n:=r.side) (by simp [a,schedule]))
      (get (e:=cell 23 6) (n:=r.dst) (by simp [a,schedule]))
      (get (e:=cell 23 7) (n:=r.limit) (by simp [a,schedule]))
      (ulim 5 (by decide)) (ulim 6 (by decide)) (ulim 7 (by decide))
    have low (i : ℕ) (small : i<64) : d.mem i=u.mem i := frame i (by omega) (by omega) (by omega)
    have load (i : ℕ) (e : Expr) (n : ℕ) (hit:(i,e,n)∈a) (tiny:i<64) : d.mem i=n := (low i tiny).trans (get hit)
    have whole (i : ℕ) (nr:i∉changed) (a:i≠header+1) (b:i≠header+5) (c:i≠header+6) := (frame i a b c).trans (keep i nr)
    have outer (k : ℕ) (hi:11 ≤ k) : d.mem (header+k)=s.mem (header+k) := whole _ (by simp [changed,loads];omega) (by omega) (by omega) (by omega)
    refine ⟨d,.seq tr st,⟨(low 23 (by decide)).trans ((keep 23 (by decide)).trans p23),(low 63 (by decide)).trans um63,
      (outer 11 (by decide)).trans he,(outer 12 (by decide)).trans ho,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,side,dst,last⟩,di.trans ui,doo.trans uo,whole⟩
    · exact load _ (cell 63 9) _ (by simp [a,schedule]) (by decide)
    · exact load _ (cell 63 10) _ (by simp [a,schedule]) (by decide)
    · exact load _ (cell 63 7) _ (by simp [a,schedule]) (by decide)
    · exact load _ (cell 63 8) _ (by simp [a,schedule]) (by decide)
    · exact load _ (cell 63 12) _ (by simp [a,schedule]) (by decide)
    · exact load _ (coordinate 1) _ (by simp [a,schedule]) (by decide)
    · exact load _ (coordinate 2) _ (by simp [a,schedule]) (by decide)
    · exact load _ (cell 23 1) _ (by simp [a,schedule]) (by decide)
    · exact load _ (cell 23 2) _ (by simp [a,schedule]) (by decide)
    · exact load _ (cell 23 3) _ (by simp [a,schedule]) (by decide)
    · exact load _ (cell 23 4) _ (by simp [a,schedule]) (by decide)
  · dsimp [prepare,assigns,loads,setHeader,coordinate,pointer,cell,Cmd.room,Expr.need];repeat' apply And.intro;all_goals decide
