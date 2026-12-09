-- Prove2me | solution 1 for DynApproxIdx.Main.native_signature_assembly
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:34:54.954473+00:00
-- url     : https://prove2.me/submissions/a29e23b9-9e01-4fbb-ba85-a01b42aa6612

import Definitions.hex_ef.hex_c5.Def_DynApproxIdx_Main_NativeSignatureAssembly
import Theorems.hex_3d.hex_5a.Thm_DynApproxIdx_Main_native_balanced_node_construction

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

private def means (B R top : ℕ) (m : ℕ → ℕ) (p : ℕ) : PointerSlot → Prop
  | .unused => True | .nil => p=0 | .tree a => placed B R top m p a
private theorem atReg (B R top : ℕ) (m : ℕ → ℕ) (r : ℕ) (x : PointerSlot) :
    x.holds B R top m r ↔ means B R top m (m r) x := by cases x <;> rfl
private theorem transport {B R top later m m' p} (v : PointerSlot) (ok : means B R top m p v) (le : top≤later)
    (same : ∀j,128 ≤ j → j<top → m' j=m j) : means B R later m' p v := by
  cases v with
  | unused => trivial
  | nil => exact ok
  | tree a => exact monotonePlaced _ ok le same
private theorem transferTable {B R top later s u T} (ht : TableHolds B R top s T) (le : top≤later)
    (regs : ∀j,20≤j → j<64 → u.mem j=s.mem j) (heap : ∀j,128 ≤ j → j<top → u.mem j=s.mem j) : TableHolds B R later u T := by
  intro j jlo jhi
  apply (atReg ..).2
  rw [regs j jlo jhi]
  exact transport _ ((atReg ..).1 (ht j jlo jhi)) le heap
private theorem assignSlot {B R top s T} (ht : TableHolds B R top s T) (dst v : ℕ) (dh : dst<64)
    (x : PointerSlot) (value : means B R top s.mem v x) :
    TableHolds B R top (s.put dst v) (Function.update T dst x) := by
  have heap (j : ℕ) (hj : 128 ≤ j) (_ : j<top) : (s.put dst v).mem j=s.mem j := by
    simp [NatState.put,Function.update_of_ne (by omega : j≠dst)]
  intro j jl jh
  apply (atReg ..).2
  by_cases e : j=dst
  · subst j;rw [Function.update_self,show (s.put dst v).mem dst=v by simp [NatState.put]];exact transport x value le_rfl heap
  · rw [Function.update_of_ne e,show (s.put dst v).mem j=s.mem j by simp [NatState.put,Function.update_of_ne e]]
    exact transport _ ((atReg ..).1 (ht j jl jh)) le_rfl heap
private theorem notJoin (j : ℕ) (hj : 20≤j) : j∉joinRegisters := by simp [joinRegisters];omega

private theorem action {R B top : ℕ} (T : PointerTable) (i : NodeAction) (s : NatState) (bf : B<R) (big : 128 ≤ top)
    (cap : top+i.words<R) (free : s.mem 6=top) (ht : TableHolds B R top s T) (valid : i.valid R T) :
    ∃ d : NatState, BEval R i.emit s i.ticks d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+i.words ∧ TableHolds B R (top+i.words) d (i.next T) ∧
      ∀j,j∉joinRegisters → j≠i.dest → (j<top ∨ top+i.words≤j) → d.mem j=s.mem j := by
  cases i with
  | link a b ar dst =>
    obtain ⟨⟨dl,dh⟩,⟨al,ah⟩,⟨bl,bh⟩,arf,x,y,hx,hy,height,count⟩ := valid
    change 20≤dst at dl
    change dst<64 at dh
    change top+13<R at cap
    have xp : placed B R top s.mem (s.mem a) x := by simpa [hx,PointerSlot.holds] using ht a al ah
    have yp : placed B R top s.mem (s.mem b) y := by simpa [hy,PointerSlot.holds] using ht b bl bh
    obtain ⟨u,build⟩ := native_balanced_node_construction.2.2.1 B R top a b ar s x y (by omega) ah (by omega) bh bf arf cap height count free xp yp
    have ht' : TableHolds B R (top+13) u T := transferTable ht (by omega)
      (fun j jl jh => build.frame j (notJoin j jl) (Or.inl (by omega)))
      (fun j jl jh => build.frame j (notJoin j (by omega)) (Or.inl jh))
    let d := u.put dst (u.mem 14)
    have read : (reg 14).small R u.mem := ⟨Or.inl (by decide),by have h:=build.root;simpa using h ▸ (show top<R by omega)⟩
    have put : BEval R (.set dst (reg 14)) u 1 d := .set read
    refine ⟨d,.seq build.trace put,build.input,build.output,?_,?_,?_⟩
    · change (u.put dst (u.mem 14)).mem 6=top+13
      rw [show (u.put dst (u.mem 14)).mem 6=u.mem 6 by simp [NatState.put,Function.update_of_ne (by omega : 6≠dst)]]
      simpa using build.cursor
    · simpa [NodeAction.next,NodeAction.dest,NodeAction.words,hx,hy,d] using
        assignSlot ht' dst (u.mem 14) dh (.tree (.fork ar x y)) build.layout
    · intro j nr ne bound
      change j≠dst at ne
      exact (show d.mem j=u.mem j by simp [d,NatState.put,Function.update_of_ne ne]).trans (build.frame j nr bound)
  | move a dst =>
    obtain ⟨⟨dl,dh⟩,⟨al,ah⟩,known⟩ := valid
    change 20≤dst at dl
    change dst<64 at dh
    have v := (atReg ..).1 (ht a al ah)
    have fits : s.mem a<R := by
      rcases known with nil|⟨x,hx⟩
      · rw [nil] at v;change s.mem a=0 at v;change top+0<R at cap;omega
      · rw [hx] at v;have endp := (before x v).2;change top+0<R at cap;omega
    let d := s.put dst (s.mem a)
    refine ⟨d,.set ⟨Or.inl ah,fits⟩,rfl,rfl,?_,?_,?_⟩
    · change (s.put dst (s.mem a)).mem 6=top+0; simpa [NatState.put,Function.update_of_ne (by omega : 6≠dst)] using free
    · exact assignSlot ht dst (s.mem a) dh (T a) v
    · intro j _ ne _;change j≠dst at ne;simp [d,NatState.put,Function.update_of_ne ne]
  | clear dst =>
    obtain ⟨⟨dl,dh⟩,_⟩ := valid
    change 20≤dst at dl
    change dst<64 at dh
    change top+0<R at cap
    let d := s.put dst 0
    refine ⟨d,.set (by change 0<R;omega),rfl,rfl,?_,?_,?_⟩
    · change (s.put dst 0).mem 6=top+0;simpa [NatState.put,Function.update_of_ne (by omega : 6≠dst)] using free
    · exact assignSlot ht dst 0 dh .nil rfl
    · intro j _ ne _;change j≠dst at ne;simp [d,NatState.put,Function.update_of_ne ne]

private theorem compile {R B : ℕ} (prog : List NodeAction) (top : ℕ) (T : PointerTable) (s : NatState)
    (bf : B<R) (big : 128 ≤ top) (cap : top+(prog.map NodeAction.words).sum<R) (free : s.mem 6=top)
    (ht : TableHolds B R top s T) (valid : Assembly.valid R T prog) :
    ∃ d : NatState, BEval R (Assembly.emit prog) s (prog.map NodeAction.ticks).sum d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+(prog.map NodeAction.words).sum ∧ TableHolds B R (top+(prog.map NodeAction.words).sum) d (Assembly.run T prog) ∧
      ∀j,j∉joinRegisters → j∉prog.map NodeAction.dest → (j<top ∨ top+(prog.map NodeAction.words).sum≤j) → d.mem j=s.mem j := by
  induction prog generalizing top T s with
  | nil => exact ⟨s,.skip _,rfl,rfl,free,ht,fun _ _ _ _ => rfl⟩
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons] at cap ⊢
    obtain ⟨u,first,ui,uo,u6,ut,uf⟩ := action T i s bf big (by omega) free ht valid.1
    obtain ⟨d,tail,di,do',d6,dt,df⟩ := ih (top+i.words) (i.next T) u (by omega) (by omega) u6 ut valid.2
    refine ⟨d,.seq first tail,di.trans ui,do'.trans uo,by simpa [Nat.add_assoc] using d6,by simpa [Assembly.run,Nat.add_assoc] using dt,?_⟩
    intro j nr nj range
    simp only [List.mem_cons,not_or] at nj
    exact (df _ nr nj.2 (by omega)).trans (uf _ nr nj.1 (by omega))
private theorem static {prog : List NodeAction} (ok : Assembly.room prog) : (Assembly.emit prog).room := by
  induction prog with
  | nil => trivial
  | cons i is ih =>
    refine ⟨?_,ih ok.2⟩
    obtain ⟨dst,src⟩ := ok.1
    cases i with
    | link a b ar dst' =>
      change dst'<64 at dst;change a<64 ∧ b<64 at src
      dsimp [NodeAction.emit,combineCall,parentCmd,parentFields,emitFields,cell,pointer,Cmd.room,Expr.need]
      repeat' apply And.intro
      all_goals first | assumption | decide
    | move a dst' => exact ⟨dst,by change 64+1≤128;decide⟩
    | clear dst' => exact ⟨dst,by decide⟩

theorem solution : NativeSignatureAssemblySpec := by
  exact ⟨fun R B top T prog s => compile (R:=R) (B:=B) prog top T s,fun _ => static⟩
