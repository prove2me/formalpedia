-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_measured_temporary_parse_row
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:00:44.713978+00:00
-- url     : https://prove2.me/submissions/3bd59d72-feb7-4626-b587-42e997215aac

import Definitions.hex_07.hex_dd.Def_DynApproxIdx_Main_NativePublishTemporaryParseRow

open DynApproxIdx.Main DynApproxIdx.Main.NativePublishTemporaryParseRow DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAddress rowAt directory)
open DynApproxIdx.Main.SignatureArena (emitFields pointer)
open DynApproxIdx.Main.NativeRawBasePublish (measure)

private theorem fitReg {R j v : ℕ} {u : NatState} (idx : j<64) (fit : v<R) (atJ : u.mem j=v) :
    (reg j).small R u.mem := ⟨Or.inl idx,atJ.symm ▸ fit⟩
private theorem preserveReg (u : NatState) (p v j : ℕ) (off : j≠p) : (u.put p v).mem j=u.mem j := by
  simp [NatState.put,Function.update_of_ne off]

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]
private theorem readVal {R s e addr word} (loc : val R s e addr) (high : 128 ≤ addr)
    (atAddr : s.mem addr=word) (fit : word < R) : val R s (.load e) word := by
  refine ⟨(congrArg s.mem loc.1).trans atAddr,loc.2,?_,?_⟩
  · rw [loc.1]
    exact Or.inr high
  · rwa [loc.1,atAddr]



private theorem population {R root n : ℕ} (u : NatState) (big : directory<R) (rootFit : root<R) (nFit : n<R)
    (ptr : u.mem 54=root) (count : (root=0 ∧ n=0) ∨ (128 ≤ root ∧ u.mem (root+12)=n)) :
    BEval R measure u 2 (u.put 5 n) := by
  have guard : (0 : Expr).small R u.mem ∧ (reg 54).small R u.mem :=
    ⟨by change 0<R;unfold directory at big;omega,Or.inl (by decide),ptr.symm ▸ rootFit⟩
  rcases count with ⟨rfl,rfl⟩ | ⟨low,stored⟩
  · have no : (reg 54).eval u.mem ≤ (0 : Expr).eval u.mem := by change u.mem 54 ≤ 0;rw [ptr]
    exact .no guard no (.set (by change 0<R;unfold directory at big;omega))
  · have yes : (0 : Expr).eval u.mem < (reg 54).eval u.mem := by change 0 < u.mem 54;omega
    have address : val R u (reg 54+12) (root+12) := addVal (regVal u 54 _ (by decide) ptr rootFit)
      ⟨rfl,by change 12<R;unfold directory at big;omega⟩
    exact .yes guard yes (putValue (readVal address (by omega) stored nFit))

private theorem rowEmit {R dst : ℕ} (off : ℕ) (es : List Expr) (s : NatState)
    (floor : 128 ≤ dst) (space : dst+off+es.length < R) (cursor : s.mem 62=dst)
    (known : ∀e∈es,(e.small R s.mem) ∧ (∀m, (∀j,j < 64 → m j=s.mem j) → e.eval m=e.eval s.mem ∧ e.small R m)) :
    ∃d,BEval R (emitFields 62 off es) s es.length d ∧
      wordsAt d.mem (dst+off) (es.map (·.eval s.mem)) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j < dst+off ∨ dst+off+es.length ≤ j → d.mem j=s.mem j := by
  induction es generalizing off s with
  | nil => exact ⟨s,.skip _,(by simp [wordsAt]),rfl,rfl,fun _ _=>rfl⟩
  | cons e es ih =>
    let val:=e.eval s.mem
    let u:=s.put (dst+off) val
    have addr : (pointer 62 off).eval s.mem=dst+off := by change s.mem 62+off=_;rw [cursor]
    have addrFit : (pointer 62 off).small R s.mem := ⟨fitReg (by decide) (by omega) cursor,by change off < R;omega⟩
    have write : BEval R (.store (pointer 62 off) e) s 1 u := by
      change BEval R _ s 1 (s.put (dst+off) (e.eval s.mem))
      rw [←addr]
      exact .store addrFit (Or.inr (by rw [addr];omega)) (known _ (by simp)).1
    have regs (j : ℕ) (tiny : j < 64) : u.mem j=s.mem j := preserveReg _ _ _ j (by omega)
    have next (x : Expr) (h : x∈es) := (known x (List.mem_cons_of_mem _ h)).2 u.mem regs
    have vals : es.map (·.eval u.mem)=es.map (·.eval s.mem) := List.map_congr_left (fun x h=>(next x h).1)
    obtain ⟨d,tr,atVals,di,doo,frame⟩:=ih (off+1) u (by simp at space;omega) ((regs _ (by decide)).trans cursor)
      (fun x h=>⟨(next x h).2,fun m keep=>by rw [(next x h).1];exact (known x (List.mem_cons_of_mem _ h)).2 m (fun j lo=>(keep _ lo).trans (regs _ lo))⟩)
    have both : BEval R (emitFields 62 off (e::es)) s (1+es.length) d := .seq write tr
    refine ⟨d,by simpa only [List.length_cons,Nat.add_comm] using both,?_,di,doo,?_⟩
    · intro i hi
      cases i with
      | zero => rw [Nat.add_zero,frame _ (Or.inl (by omega))];simp [u,NatState.put,val]
      | succ i =>
        rw [vals] at atVals
        have tail : i<(es.map (·.eval s.mem)).length := by simpa using hi
        have w := atVals i tail
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using w
    · intro j keep
      have offCell : j≠dst+off := by simp at keep;omega
      exact (frame _ (by simp at keep;omega)).trans (preserveReg _ _ _ j offCell)


private theorem regular {R i v : ℕ} {s : NatState} (j : i<64) (fit : v<R) (exactV : s.mem i=v) :
    (reg i).small R s.mem ∧
      (∀m, (∀j,j<64 → m j=s.mem j) → (reg i).eval m=(reg i).eval s.mem ∧ (reg i).small R m) := by
  refine ⟨fitReg j fit exactV,?_⟩
  intro m same
  have eq:=same i j
  exact ⟨eq,Or.inl j,(eq.trans exactV).symm ▸ fit⟩

theorem solution : NativePublishTemporaryParseRow.Spec := by
  constructor
  · intro R D j r s ready
    obtain ⟨lo,cap,large⟩:=ready.addr
    obtain ⟨p,root,side,companion⟩:=ready.ready
    have rootFit := ready.fields r.source (by simp [PassRow.words])
    have nFit := ready.fields r.population (by simp [PassRow.words])
    have sideFit := ready.fields r.side (by simp [PassRow.words])
    have compFit := ready.fields r.companion (by simp [PassRow.words])
    let u:=s.put 5 r.population
    have measured : BEval R measure s 2 u := population s (by exact large) rootFit nFit root ready.population
    have ptr : u.mem 62=rowAddress D j := (preserveReg _ _ _ _ (by decide)).trans p
    have p54 : u.mem 54=r.source := (preserveReg _ _ _ _ (by decide)).trans root
    have p5 : u.mem 5=r.population := by simp [u,NatState.put]
    have p46 : u.mem 46=r.side := (preserveReg _ _ _ _ (by decide)).trans side
    have p48 : u.mem 48=r.companion := (preserveReg _ _ _ _ (by decide)).trans companion
    have constants : (if r.half then 1 else 0 : ℕ)<R := by split <;> omega
    have privateData : ∀e∈rowFields r.half,e.small R u.mem ∧
        (∀m,(∀j,j<64 → m j=u.mem j) → e.eval m=e.eval u.mem ∧ e.small R m) := by
      intro e h
      simp only [rowFields,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl
      · exact regular (by decide) rootFit p54
      · exact regular (by decide) nFit p5
      · exact ⟨constants,fun _ _=>⟨rfl,constants⟩⟩
      · exact regular (by decide) sideFit p46
      · exact regular (by decide) compFit p48
    obtain ⟨d,writes,published,di,doo,frame⟩:=rowEmit 0 (rowFields r.half) u lo (by change rowAddress D j+5<R;exact cap)
      ptr privateData
    have exactWords : (rowFields r.half).map (·.eval u.mem)=r.words := by
      change [u.mem 54,u.mem 5,(if r.half then 1 else 0),u.mem 46,u.mem 48]=_
      simp [PassRow.words,p54,p5,p46,p48]
    refine ⟨d,.seq measured writes,?_,di,doo,?_⟩
    · rw [exactWords] at published
      intro i
      exact published i.val i.isLt
    · intro l no safe
      exact (frame _ (by change l<rowAddress D j ∨ rowAddress D j+5≤l;exact safe)).trans (preserveReg _ _ _ _ no)
  · intro half
    cases half <;> dsimp [program,NativeRawBasePublish.measure,rowFields,modeWord,emitFields,SignatureArena.cell,pointer,Cmd.room,Expr.need] <;> decide
