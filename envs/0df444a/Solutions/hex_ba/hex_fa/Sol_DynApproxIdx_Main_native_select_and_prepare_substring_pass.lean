-- Prove2me | solution 1 for DynApproxIdx.Main.native_select_and_prepare_substring_pass
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:15:29.284763+00:00
-- url     : https://prove2.me/submissions/af51e2f0-74b8-4792-a82c-3abf630a4ce3

import Definitions.hex_e9.hex_7d.Def_DynApproxIdx_Main_NativeWordFringePhaseSelect
import Theorems.hex_f2.hex_e1.Thm_DynApproxIdx_Main_native_prepare_sampled_directory_row
import Theorems.hex_bf.hex_66.Thm_DynApproxIdx_Main_native_branch_on_two_bounded_words
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeFringeLayerController NativeNumericFormation
open NativeWordFringePhaseSelect
open SignatureArena (cell pointer)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem tagSmall (a : NativeFringeDirectory.Row) : NativeFringeDirectory.tag a.mode ≤ 1 := by
  cases a.mode <;> decide

private theorem readMode (R p t : ℕ) (s : NatState) (ptr:s.mem 23=p) (lo:128 ≤ p) (pc:p<R)
    (data:s.mem p=t) (tc:t<R) : BEval R loadTag s 2 ((s.put 55 t).put 56 0) := by
  have rr : (cell 23 0).eval s.mem=t := by change s.mem (s.mem 23+0)=t;simpa only [ptr,Nat.add_zero] using data
  have sm : (cell 23 0).small R s.mem :=
    ⟨⟨⟨Or.inl (by decide),by rw [ptr];exact pc⟩,by change 0<R;omega⟩,Or.inr (by change 128 ≤ s.mem 23+0;omega),rr.trans_lt tc⟩
  have tr : BEval R (.set 55 (cell 23 0)) s 1 (s.put 55 t) := rr ▸ Executes.set sm
  exact .seq tr (.set (by change 0<R;omega))

private theorem keepPrepared (C : NativeFringeDirectoryWalk.Context) (p : ℕ) (a : NativeFringePhaseRow.Row) (j : Layer) (s d : NatState)
    (lo:128 ≤ C.header) (prep:NativeFringePhaseRow.Prepared C p a j s)
    (regs:∀i∈([16,17,18,19,20,23,36,37,44,45,46,50,63]:List ℕ),d.mem i=s.mem i)
    (high:∀i,128 ≤ i → d.mem i=s.mem i) : NativeFringePhaseRow.Prepared C p a j d := by
  obtain ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩,plane⟩:=prep
  have hdr (i : ℕ) : d.mem (C.header+i)=s.mem (C.header+i) := high _ (by omega)
  exact ⟨⟨(regs 23 (by decide)).trans h0,(regs 63 (by decide)).trans h1,(hdr 11).trans h2,(hdr 12).trans h3,
    (regs 16 (by decide)).trans h4,(regs 17 (by decide)).trans h5,(regs 18 (by decide)).trans h6,(regs 19 (by decide)).trans h7,
    (regs 20 (by decide)).trans h8,(regs 45 (by decide)).trans h9,(regs 50 (by decide)).trans h10,(regs 36 (by decide)).trans h11,
    (regs 37 (by decide)).trans h12,(regs 44 (by decide)).trans h13,(regs 46 (by decide)).trans h14,
    (hdr 1).trans h15,(hdr 5).trans h16,(hdr 6).trans h17⟩,fun i hi=>(high (C.header+13+i) (by omega)).trans (plane i hi)⟩

private theorem observed {w : ℕ} (s : Config w) : Matches (observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

theorem solution : NativeWordFringePhaseSelect.Spec := by
  intro σ w pc half runs p C a j P ω c wl ready wide here entry
  let s:=observe c
  have hh : 128 ≤ C.header := ready.2.1.1
  have pp : C.header+18 ≤ p := ready.2.1.2.1
  have pa : p+12 ≤ C.stop := ready.2.1.2.2.1
  have bound : C.stop < cap σ := ready.2.1.2.2.2.1
  have image := ready.2.2.1
  obtain ⟨z,tr,prep,frame,zi,zo⟩:=native_prepare_sampled_directory_row.1 (cap σ) C p a j s ready
  let t:=NativeFringeDirectory.tag a.directory.mode
  have tc : t < cap σ := by have := tagSmall a.directory;change t≤1 at this;omega
  have m : s.mem p=t := by
    have read:=image 0 (by simp [NativeFringePhaseRow.Row.words,NativeFringeDirectory.Row.words])
    simpa [t,NativeFringePhaseRow.Row.words,NativeFringeDirectory.Row.words] using read
  have zm : z.mem p=t := (frame _ (by simp [NativeFringeDirectory.changed,NativeFringeDirectory.loads];omega)
    (by omega) (by omega) (by omega) (.inr (by omega))).trans m
  let v:=(z.put 55 t).put 56 0
  have runT : BEval (cap σ) loadTag z 2 v := readMode _ p t z prep.1.1 (by omega) (by omega) zm tc
  have ex : BEval (cap σ) setupCmd s 23 v := .seq tr runT
  have room : setupCmd.room := ⟨native_prepare_sampled_directory_row.2,by dsimp [loadTag,Cmd.room,cell,pointer,Expr.need];decide⟩
  have store (i:ℕ) (a:i≠55) (b:i≠56) : v.mem i=z.mem i := (putEq _ _ _ _ b).trans (putEq _ _ _ _ a)
  obtain ⟨k,kt,point,link,inside,peaks⟩:=native_command_link _ room σ w wide s v 23 ex P ω pc c entry (leftAt here) (observed c)
  let u:=DynBrooks.run P ω c k
  have nextCode : At P (branchAt pc) (NativeBranchBoundedUnsigned.code 54 56 55 half runs) := by
    have v:=afterAt (A:=setupCmd.emit.code pc) (B:=NativeBranchBoundedUnsigned.code 54 56 55 half runs) here
    rw [blen] at v
    exact v
  have r55 : (u.mem 55).toNat=t := (link.mem 55 (.inl (by decide))).trans (by simp [v,NatState.put])
  have r56 : (u.mem 56).toNat=0 := (link.mem 56 (.inl (by decide))).trans (by simp [v,NatState.put])
  have pow : 8 ≤ 2^w := by exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ w by omega)
  have small : t ≤ 1 := tagSmall a.directory
  obtain ⟨br,fr,ui,uo,op2,pk2⟩:=native_branch_on_two_bounded_words w (branchAt pc) 54 56 55 0 t half runs P ω u nextCode point r56 r55 (by omega) (by omega)
  let b:=NativeBranchBoundedUnsigned.ticks 0 t
  let d:=DynBrooks.run P ω u b
  have atD : d.pc=destination a.directory.mode half runs := by
    refine br.trans ?_
    cases h:a.directory.mode <;> simp [NativeBranchBoundedUnsigned.target,destination,t,h,NativeFringeDirectory.tag]
  have memD (i : ℕ) (outside:Outside 64 i) (a:i≠54) (b:i≠55) (c:i≠56) : (observe d).mem i=z.mem i :=
    (congrArg BitVec.toNat (fr i a)).trans ((link.mem i outside).trans (store i b c))
  have readyD : NativeFringePhaseRow.Prepared C p a j (observe d) := by
    apply keepPrepared C p a j z (observe d) hh prep
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      apply memD i (.inl (by omega)) <;> omega
    · intro i hi;exact memD i (.inr hi) (by omega) (by omega) (by omega)
  have bPos : 1 ≤ b := by unfold b NativeBranchBoundedUnsigned.ticks;split <;> omega
  have bCap : b ≤ 3 := by unfold b NativeBranchBoundedUnsigned.ticks;split <;> omega
  have a1 : Progress P ω c k 0 := ⟨fun i hi=>(inside i hi).2.2,fun i hi=>by
    simpa using (peaks i hi).2.trans (add_le_add le_rfl (by exact_mod_cast hi))⟩
  have a2 : Progress P ω u b 0 := ⟨op2,fun i hi=>by simpa using (pk2 i hi).2.trans (add_le_add le_rfl (by exact_mod_cast bPos))⟩
  have full:=join P ω c k b 0 0 a1 a2
  refine ⟨k+b,by unfold budget;omega,?_⟩
  dsimp only
  rw [splitTime P ω c k b]
  refine ⟨atD,readyD,?_,ui.trans (link.input.trans zi),uo.trans (link.output.trans zo),full.1,?_⟩
  · intro i outside a b c nr h1 h5 h6 gap
    exact (memD i outside a b c).trans (frame i nr h1 h5 h6 gap)
  · intro i hi
    refine ⟨?_,by simpa using full.2 i hi⟩
    by_cases q:i≤k
    · exact (peaks i q).1
    rw [show i=k+(i-k) by omega,splitTime]
    exact ((pk2 (i-k) (by omega)).1).trans (peaks k le_rfl).1
