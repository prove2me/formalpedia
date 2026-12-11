-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_letter_edit_with_dictionary_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T13:05:21.702905+00:00
-- url     : https://prove2.me/submissions/dd4f6fc4-5c23-479e-9b93-fdcbdf23d43b

import Definitions.hex_63.hex_e1.Def_DynApproxIdx_Main_NativeRunLetterEditOrigin
import Theorems.hex_29.hex_cb.Thm_DynApproxIdx_Main_native_start_measured_edit_directory
import Theorems.hex_3c.hex_bf.Thm_DynApproxIdx_Main_native_run_edit_directory_with_dictionary_origin
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM DirectoryParseRepair NativeRunEditDirectory NativeLetterIngress NativeStartEditDirectory
open NativeRunLetterEditOrigin
set_option maxHeartbeats 3200000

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

private theorem patchSize (e : Edit) (T : List ℕ) (i : ℕ) :
    (initial e T i).old.length=e.oldLength ∧ (initial e T i).new.length=e.newLength := by
  simp [initial,Cut]

theorem solution : NativeRunLetterEditOrigin.Spec := by
  intro w pc K finish layers B top wb bo bn row rb p i t L e base T s time slack kp wide h ob nb schedule body sp
  dsimp only
  let cmd:=NativeStartEditDirectory.program
  let start:=TemporarySideJournal.observe s
  obtain ⟨n,words,u,d,L',nt,wt,tr,di,doo,prep⟩:=native_start_measured_edit_directory.1 (cap K.σ) B top wb bo bn row rb p i t L e base T start h ob nb
  have atEntry : At K.P pc (cmd.emit.code pc) := leftAt body
  have atLoop : At K.P K.pc (NativeEditDirectoryWalk.code K.pc) := by
    rw [kp]
    have h := afterAt (A:=cmd.emit.code pc) (B:=NativeEditDirectoryWalk.code (startAt pc)) body
    rw [blen] at h;exact h
  have obs : Matches start (view s) := ⟨fun _ _=>rfl,rfl,rfl⟩
  obtain ⟨m,mt,mp,matchD,live,peak⟩:=native_command_link cmd native_start_measured_edit_directory.2 K.σ w wide start d n tr K.P K.ω pc s sp atEntry obs
  let c:=run K.P K.ω s m
  have plan:=schedule u d c words L' prep matchD mp (peak m le_rfl).1
  have cp : c.pc=K.pc := mp.trans kp.symm
  obtain ⟨l,lt,dp,pass,endEdit,applies,oldLen,newLen,ci,co,stepLive,stepPeak⟩:=native_run_edit_directory_with_dictionary_origin w K finish layers (initial e T i) 0
    (T.map ParseSymbol.letter) (textChange e T i) c time slack prep.entered.edit plan atLoop cp
  have dur : m ≤ NativeRunLetterEditOrigin.budget t base e := mt.trans (Nat.mul_le_mul_left _ nt)
  have ei : c.input=s.input := matchD.input.trans di
  have eo : c.output=s.output := matchD.output.trans doo
  have entryAfter : (run K.P K.ω c l).pc=exitAt pc := by unfold exitAt;rw [←kp];exact dp
  have count:=patchSize e T i
  rw [count.1] at oldLen
  rw [count.2] at newLen
  refine ⟨m+l,by omega,?_⟩
  rw [splitTime]
  refine ⟨entryAfter,pass,endEdit,applies,oldLen,newLen,ci.trans ei,co.trans eo,?_,?_⟩
  · intro j hj
    by_cases small : j < m
    · exact (live j small).2.2
    rw [show j=m+(j-m) by omega,splitTime]
    exact stepLive _ (by omega)
  · intro j hj
    by_cases small : j ≤ m
    · have hml : (↑j:ℕ∞) ≤ ↑(m+l) := by exact_mod_cast hj
      exact (peak j small).2.trans ((add_le_add le_rfl hml).trans (self_le_add_right _ _))
    · rw [show j=m+(j-m) by omega,splitTime]
      calc
        _ ≤ usedCells c+↑l+↑slack := stepPeak _ (by omega)
        _ ≤ usedCells s+↑m+↑l+↑slack := add_le_add (add_le_add (peak m le_rfl).2 le_rfl) le_rfl
        _ = _ := by push_cast;abel
