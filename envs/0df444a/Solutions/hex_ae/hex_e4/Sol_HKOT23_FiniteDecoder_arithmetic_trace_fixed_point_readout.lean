-- Prove2me | solution 1 for HKOT23.FiniteDecoder.arithmetic_trace_fixed_point_readout
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:05:23.332293+00:00
-- url     : https://prove2.me/submissions/04545672-1f31-48b5-9331-0a678e707eab

import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Theorems.hex_ea.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_add
import Theorems.hex_d2.hex_d2.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_div
import Theorems.hex_23.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_other

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.all false

open QAlgorithms HermiteWordCircuit HermiteWordCircuit.Prefix
open QuantumLTF.Membership.Supplement Section5Verified.HermiteArithmetic

namespace HKOT23.FiniteDecoder

theorem emitWordProgram_size {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (code : List (WordInstruction m)) :
    (emitWordProgram P zero one regs code).1.gates.length ≤
      P.gates.length+(code.map fun i => i.op.cost).sum := by
  induction code generalizing P with
  | nil => simp [emitWordProgram]
  | cons i is ih =>
      rw [emitWordProgram]
      have h := i.op.size_bound P zero one (regs ∘ i.read)
      let S := emitWordInstruction P zero one regs i
      have h' := ih S.1 (S.2.1 zero) (S.2.1 one) S.2.2
      simp only [List.map_cons,List.sum_cons]
      apply h'.trans
      have hS : S.1.gates.length ≤ P.gates.length+i.op.cost := h
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right hS ((is.map fun i => i.op.cost).sum)

theorem emitWordInstruction_correct {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (i : WordInstruction m) (x : Fin n → Bool)
    (hz : P.bit x zero=false) (ho : P.bit x one=true)
    (hs : i.op.valid ((fun j => signedValue (P.bit x ∘ regs j)) ∘ i.read)) :
    let T := emitWordInstruction P zero one regs i
    (fun j => signedValue (T.1.bit x ∘ T.2.2 j)) =
      runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i := by
  let S := i.op.extend P zero one (regs ∘ i.read)
  change (fun j => signedValue (S.1.bit x ∘ Function.update
    (fun j => S.2.1 ∘ regs j) i.write S.2.2 j)) = _
  funext j
  by_cases hj : j=i.write
  · subst j
    rw [Function.update_self]
    change signedValue (S.1.bit x ∘ S.2.2) = _
    rw [show runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i i.write =
      i.op.value ((fun j => signedValue (P.bit x ∘ regs j)) ∘ i.read) from Function.update_self ..]
    exact i.op.correct P zero one (regs ∘ i.read) x hz ho hs
  · rw [Function.update_of_ne hj]
    change signedValue (S.1.bit x ∘ (S.2.1 ∘ regs j)) = _
    rw [show S.1.bit x ∘ (S.2.1 ∘ regs j) = P.bit x ∘ regs j from
      funext (fun k => i.op.preserve P zero one (regs j k) (regs ∘ i.read) x)]
    unfold runWordInstruction
    rw [Function.update_of_ne hj]

theorem emitWordProgram_correct {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (code : List (WordInstruction m)) (x : Fin n → Bool)
    (hz : P.bit x zero=false) (ho : P.bit x one=true)
    (hs : WordProgramSafe (fun j => signedValue (P.bit x ∘ regs j)) code) :
    let T := emitWordProgram P zero one regs code
    (fun j => signedValue (T.1.bit x ∘ T.2.2 j)) =
      runWordProgram (fun j => signedValue (P.bit x ∘ regs j)) code := by
  induction code generalizing P with
  | nil => rfl
  | cons i is ih =>
      rw [emitWordProgram]
      let S := emitWordInstruction P zero one regs i
      have hv : (fun j => signedValue (S.1.bit x ∘ S.2.2 j)) =
        runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i :=
        emitWordInstruction_correct P zero one regs i x hz ho hs.1
      have hz' : S.1.bit x (S.2.1 zero) = false :=
        (i.op.preserve P zero one zero (regs ∘ i.read) x).trans hz
      have ho' : S.1.bit x (S.2.1 one) = true :=
        (i.op.preserve P zero one one (regs ∘ i.read) x).trans ho
      have hs' : WordProgramSafe (fun j => signedValue (S.1.bit x ∘ S.2.2 j)) is := by
        rw [hv]
        exact hs.2
      have H := ih S.1 (S.2.1 zero) (S.2.1 one) S.2.2 hz' ho' hs'
      dsimp only at H
      rw [hv] at H
      exact H


private theorem implementation_exists {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    ∃ j : WordInstruction (r*2), Implements j i := by
  obtain ⟨op,dst⟩ := i
  have H := qht_arithmetic_word_other r hr
  cases op with
  | constant a => exact H.1 a dst
  | neg a => exact H.2.1 a dst
  | add a b => exact qht_arithmetic_word_add r a b dst
  | mul a b => exact H.2.2.1 a b dst
  | div a b => exact qht_arithmetic_word_div r a b dst
  | sqrt a => exact H.2.2.2.1 a dst
  | select a b c => exact H.2.2.2.2 a b c dst

noncomputable def lowerInstruction {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    WordInstruction (r*2) :=
  Classical.choose (implementation_exists hr i)

theorem lowerStep {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (i : Instruction) :
    runWordInstruction u (lowerInstruction hr i) = i.step u :=
  (Classical.choose_spec (implementation_exists hr i)).1 u

theorem lowerValid {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (i : Instruction) :
    (lowerInstruction hr i).op.valid (u ∘ (lowerInstruction hr i).read) ↔ i.op.fits (r*2) u :=
  (Classical.choose_spec (implementation_exists hr i)).2.1 u

theorem lowerRun {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (is : List Instruction) :
    runWordProgram u (is.map (lowerInstruction hr)) = run u is := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    change runWordProgram (runWordInstruction u (lowerInstruction hr i))
      (is.map (lowerInstruction hr)) = run (i.step u) is
    rw [lowerStep,ih]

theorem lowerSafe {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (is : List Instruction) :
    WordProgramSafe u (is.map (lowerInstruction hr)) ↔ safe (r*2) u is := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    change (let j := lowerInstruction hr i
      j.op.valid (u ∘ j.read) ∧ WordProgramSafe (runWordInstruction u j) (is.map (lowerInstruction hr))) ↔
      (i.op.fits (r*2) u ∧ safe (r*2) (i.step u) is)
    dsimp only
    rw [lowerValid hr u i,lowerStep,ih]

theorem lowerCost {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    (lowerInstruction hr i).op.cost ≤ 64*(r*2+1)^2 :=
  (Classical.choose_spec (implementation_exists hr i)).2.2

theorem lowerProgramCost {r : ℕ} (hr : 3 ≤ r) (is : List Instruction) :
    ((is.map (lowerInstruction hr)).map fun i => i.op.cost).sum ≤ 64*(r*2+1)^2*is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (lowerCost hr i) ih).trans_eq (Nat.add_comm ..)

theorem lowerIntegerTrace {n r : ℕ} (hr : 3 ≤ r) (P : Prefix n)
    (zero one : Wire P) (regs : WordState P (r*2)) (code : List Instruction) :
    ∃ (Q : Prefix n) (out : WordState Q (r*2)),
      Q.gates.length ≤ P.gates.length + 64*(r*2+1)^2*code.length ∧
        ∀ x : Qubits n, P.bit x zero = false → P.bit x one = true →
          let u := fun j => signedValue (P.bit x ∘ regs j)
          safe (r*2) u code →
          ∀ j, signedValue (Q.bit x ∘ out j) = run u code j := by
  let L := code.map (lowerInstruction hr)
  let T := emitWordProgram P zero one regs L
  refine ⟨T.1,T.2.2,?_,?_⟩
  · exact (emitWordProgram_size P zero one regs L).trans (Nat.add_le_add_left (lowerProgramCost hr code) _)
  · intro x hz ho u hs j
    have H := emitWordProgram_correct P zero one regs L x hz ho ((lowerSafe hr u code).2 hs)
    exact (congrFun H j).trans (congrFun (lowerRun hr u code) j)

end HKOT23.FiniteDecoder

open HKOT23.FiniteDecoder
open QAlgorithms QuantumLTF.Membership HermiteWordCircuit.Prefix

private theorem valueLE_sum {m : ℕ} (u : Fin m → Bool) :
    valueLE u = ∑ i : Fin m, 2^i.val * digit (u i) := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      rw [valueLE, ih, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem valueLE_reverse {m : ℕ} (u : Fin m → Bool) :
    bitsToNat (u ∘ Fin.rev) = valueLE u := by
  rw [valueLE_sum, bitsToNat]
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  change (if u i.rev then 2^(m-1-i.val) else 0) = 2^(i.rev.val)*digit (u i.rev)
  rw [Fin.val_rev]
  cases u i.rev <;> simp [digit, Nat.sub_sub, Nat.add_comm]

private theorem offset_readout (m f : ℕ) (u : Fin (m+2) → Bool) (a : ℤ)
    (hlo : -(2:ℤ)^m ≤ a) (hu : signedValue u = a + (2:ℤ)^m) :
    fpVal (m+1) f (fun i => u i.rev.succ) = (a:ℝ)/(2:ℝ)^f := by
  let v : Fin (m+1) → Bool := fun i => u i.succ
  have H := valueLE_reverse v
  have hnum : (valueLE v:ℤ) = a + (2:ℤ)^m := by
    have H' : (if u 0 then -(valueLE v:ℤ) else (valueLE v:ℤ)) =
        a + (2:ℤ)^m := hu
    cases t : u 0 with
    | false => simpa [t] using H'
    | true =>
        simp only [t, Bool.true_eq, if_true] at H'
        have hv : 0 ≤ (valueLE v:ℤ) := Int.natCast_nonneg _
        omega
  unfold fpVal
  rw [show bitsToNat (fun i : Fin (m+1) => u i.rev.succ) = valueLE v from H, pow_succ]
  have hR : (valueLE v:ℝ) = (a:ℝ)+(2:ℝ)^m := by exact_mod_cast hnum
  rw [hR]
  congr 1
  ring

open QuantumLTF.Membership

private theorem fixed_binary_offset {k : ℕ} (hk : 0 < k) (f : ℕ)
    (u : Fin (k+1) → Bool) (a : ℤ)
    (hlo : -(2:ℤ)^(k-1) ≤ a) (hu : signedValue u = a + (2:ℤ)^(k-1)) :
    fpVal k f (fun i => u i.rev.succ) = (a:ℝ)/(2:ℝ)^f := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one] at hlo hu
    exact offset_readout k f u a hlo hu

theorem solution {n J : ℕ} (r f : ℕ) (hr : 3 ≤ r) (P : Prefix n)
    (zero one : Wire P) (regs : WordState P (r*2)) (code : List Instruction)
    (register : Fin J → ℕ) (value : Qubits n → Fin J → ℤ)
    (hz : ∀ x : Qubits n, P.bit x zero = false)
    (ho : ∀ x : Qubits n, P.bit x one = true)
    (safe_code : ∀ x : Qubits n,
      let u := fun j => signedValue (P.bit x ∘ regs j)
      safe (r*2) u code ∧ ∀ j,
        -(2:ℤ)^(r*2-1) ≤ value x j ∧
        run u code (register j) = value x j + (2:ℤ)^(r*2-1)) :
    ∃ (C : BoolCircuit n (J*(r*2))) (out : Fin J → Fin (r*2) ↪ Fin (J*(r*2))),
      C.WellFormed ∧ C.size ≤ P.gates.length+64*(r*2+1)^2*code.length ∧
        ∀ x j, fpVal (r*2) f (C.eval x ∘ out j) = (value x j:ℝ)/(2:ℝ)^f := by
  obtain ⟨Q,words,sz,hwords⟩ := lowerIntegerTrace hr P zero one regs code
  let out (j : Fin J) : Fin (r*2) ↪ Fin (J*(r*2)) :=
    ⟨fun i => finProdFinEquiv (j,i),fun i k H => congrArg Prod.snd (finProdFinEquiv.injective H)⟩
  let O (k : Fin (J*(r*2))) : Wire Q :=
    words (register (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2.rev.succ
  let C := Q.toCircuit O
  refine ⟨C,out,Q.toCircuit_valid O,sz,?_⟩
  intro x j
  have E : C.eval x ∘ out j = fun i => Q.bit x (words (register j) i.rev.succ) := by
    funext i
    change Q.bit x (O (finProdFinEquiv (j,i))) = _
    simp only [O,Equiv.symm_apply_apply]
  rw [E]
  have hk : 0 < r*2 := by omega
  have H := hwords x (hz x) (ho x) (safe_code x).1 (register j)
  have he : signedValue (Q.bit x ∘ words (register j)) = value x j + (2:ℤ)^(r*2-1) :=
    H.trans ((safe_code x).2 j).2
  exact fixed_binary_offset hk f (Q.bit x ∘ words (register j)) (value x j)
    ((safe_code x).2 j).1 he
