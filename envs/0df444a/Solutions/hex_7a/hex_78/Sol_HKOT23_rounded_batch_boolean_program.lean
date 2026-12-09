-- Prove2me | solution 1 for HKOT23.rounded_batch_boolean_program
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T00:58:00.651369+00:00
-- url     : https://prove2.me/submissions/dbf7119c-0f0f-40a7-a253-7ad6556d1c2d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Theorems.hex_ea.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_add
import Theorems.hex_d2.hex_d2.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_div
import Theorems.hex_23.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_other

import Theorems.hex_aa.hex_b1.Thm_HKOT23_rounded_batch_signed_word_program
import Mathlib
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option linter.all false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator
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

private theorem lower_readout {n J : ℕ} (r f : ℕ) (hr : 3 ≤ r) (P : Prefix n)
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

private theorem all_false_value (k : ℕ) : valueLE (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [valueLE,digit,ih]

private theorem init_input {n : ℕ} (hn : 0 < n) (k : ℕ)
    (source : ℕ → Option (Fin n)) :
    ∃ (P : Prefix n) (zero one : Wire P) (regs : WordState P (k+1)),
      P.gates.length = 3 ∧ ∀ x : Qubits n,
      P.bit x zero = false ∧ P.bit x one = true ∧
        ∀ j, signedValue (P.bit x ∘ regs j) =
          if (source j).any x then -1 else 0 := by
  let A := Prefix.empty n
  let a : Wire A := ⟨0,hn⟩
  let B := A.append .not a a
  let bb := A.lift .not a a a
  let nb := A.last .not a a
  let C := B.append .and bb nb
  let c := B.last .and bb nb
  let P := C.append .not c c
  let zero := C.lift .not c c c
  let one := C.last .not c c
  let src (i : Fin n) : Wire P := ⟨i,by have := i.isLt; omega⟩
  let reg (j : ℕ) : Wire P := ((source j).map src).getD zero
  let regs (j : ℕ) (i : Fin (k+2)) : Wire P :=
    if i.val ≤ 1 then reg j else zero
  have Psize : P.gates.length = 3 := by rfl
  refine ⟨P,zero,one,regs,Psize,?_⟩
  intro x
  have hz : P.bit x zero = false := by
    change (C.append .not c c).bit x (C.lift .not c c c) = false
    dsimp [C,c,B,bb,nb]
    rw [lift_bit,last_bit,lift_bit,last_bit]
    cases A.bit x a <;> rfl
  have ho : P.bit x one = true := by
    change (C.append .not c c).bit x (C.last .not c c) = true
    have H := hz
    change (C.append .not c c).bit x (C.lift .not c c c) = false at H
    rw [lift_bit] at H
    simp [H]
  have hbit (j : ℕ) : P.bit x (reg j) = (source j).any x := by
    cases H : source j with
    | none => simpa [reg,H] using hz
    | some i => simpa only [reg,H,Option.map_some,Option.getD_some,Option.any_some] using P.starts_with_inputs x i
  refine ⟨hz,ho,?_⟩
  intro j
  have ha : (fun i : Fin k => P.bit x (regs j i.succ.succ)) = fun _ => false := by
    funext i
    have h : ¬ i.succ.succ.val ≤ 1 := by simp
    simp [regs,h,hz]
  unfold signedValue
  have H0 : (P.bit x ∘ regs j) 0 = (source j).any x := by simp [regs,hbit]
  rw [H0,valueLE]
  have H1 : (P.bit x ∘ regs j) (Fin.succ 0) = (source j).any x := by simp [regs,hbit]
  rw [H1]
  change (if (source j).any x then -((digit ((source j).any x)+2*valueLE
    (fun i : Fin k => P.bit x (regs j i.succ.succ)) : ℕ) : ℤ)
    else ((digit ((source j).any x)+2*valueLE
    (fun i : Fin k => P.bit x (regs j i.succ.succ)) : ℕ) : ℤ)) = _
  rw [ha,all_false_value]
  cases (source j).any x <;> simp [digit]

open Classical in
theorem solution
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ C ≤ C' ∧ ∃ k' : ℕ, k ≤ k' ∧
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∀ (m : ℕ) (P : PureTomography b m) (h : ℕ)
        (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
        (V : Qubits h → Matrix.unitaryGroup (Fin (2^b)) ℂ)
        (L h₀ : ℕ) (loc : Fin m → Fin L → Fin h₀ ↪ Fin P.seedBits)
        (num : Qubits h₀ → Section5IntegerMatrix (2^b)),
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (∃ hbatch : ℕ, m = 2^hbatch) →
        (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) →
        (2:ℝ)^h₀ ≤ C*(b+1)^k →
        (∀ w, (num w).Bounded 5) →
        (∀ r j, (V (seed r j)).val = ((5:ℂ)^L)⁻¹ •
          ((List.ofFn (fun t : Fin L => num (r ∘ loc j t))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one (2^b))).toRational.toComplex) →
        ∃ (width fractionalBits outCount : ℕ)
          (c : BoolCircuit (P.seedBits+m*b) outCount)
          (real imag : Qubits b → Fin width ↪ Fin outCount),
          c.WellFormed ∧
          ((3*c.size+2*outCount : ℕ):ℝ) ≤ C'*((2:ℝ)^b/τ)^k' ∧
          (width : ℝ)+(fractionalBits : ℝ) ≤ C'*(1+Real.log ((2:ℝ)^b/τ))^k' ∧
          let d : ℕ := 2^b
          let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
          let Y := Qubits (P.seedBits+m*b)
          let r0 := Real.sqrt τ/2000
          ∃ (kpow : ℕ) (A : Y → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
            (jmax : Y → Fin d)
            (R : Matrix.unitaryGroup (Fin d) ℂ → Fin d → Matrix (Fin d) (Fin d) ℂ),
            400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(kpow+1) ∧
            (∀ y : Y, IsSelfAdjoint (A y) ∧
              (∀ i, ‖((A y)^(kpow+1)) (section5_coordinate_ket i)‖ ≤
                ‖((A y)^(kpow+1)) (section5_coordinate_ket (jmax y))‖) ∧
              F (WithLp.toLp 2 (fun i : Qubits b =>
                (fpVal width fractionalBits (c.eval y ∘ real i) : ℂ) +
                  Complex.I * (fpVal width fractionalBits (c.eval y ∘ imag i) : ℂ))) =
                ((A y)^(kpow+1)) (section5_coordinate_ket (jmax y))) ∧
            (∀ V j, ‖R V j - columnProjector V.val j‖ ≤ r0/((d:ℝ)+1)) ∧
            ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 →
              let B := Matrix.vecMulVec (F u).ofLp (star (F u).ofLp)
              let rounded (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :=
                (((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t).1 (x t).2) - 1
              MeasurableSet {x | 2*r0 < ‖B - rounded x‖} ∧
              ∀ r : Qubits P.seedBits, ∀ x : Fin m → Qubits b,
                ‖A (Fin.append r (PureTomography.flatSamples x)) - rankOne ℂ (F u) (F u)‖ =
                  ‖B-rounded (fun j => (V (seed r j),bitsEquivFin b (x j)))‖ := by
  obtain ⟨C',hC',hle,k',hk',build⟩ := HKOT23.rounded_batch_signed_word_program C hC k
  refine ⟨C',hC',hle,k',hk',?_⟩
  intro b hb τ hτ hτ' m P h seed V L h₀ loc num hm hpow hL hh₀ hnum hV
  obtain ⟨rword,f,inputs,code,reReg,imReg,reValue,imValue,hrword,hgate,hwidth,hsafe,
    kpow,A,jmax,R,hp,ha,hR,hstat⟩ :=
    build b hb τ hτ hτ' m P h seed V L h₀ loc num hm hpow hL hh₀ hnum hV
  let d : ℕ := 2^b
  let n := P.seedBits+m*b
  let J := d*2
  have hn : 0 < n := by
    obtain ⟨j,rfl⟩ := hpow
    dsimp [n]
    have H := Nat.two_pow_pos j
    positivity
  obtain ⟨P₀,zero,one,regs,hsize,hinit⟩ := init_input hn (rword*2-1) inputs
  have Hwidth : rword*2-1+1 = rword*2 := by omega
  revert regs hinit
  rw [Hwidth]
  intro regs hinit
  let ix := (finProdFinEquiv : Fin d × Fin 2 ≃ Fin J)
  let reg (j : Fin J) := if (ix.symm j).2 = 0 then reReg ((bitsEquivFin b).symm (ix.symm j).1)
    else imReg ((bitsEquivFin b).symm (ix.symm j).1)
  let value (y : Qubits n) (j : Fin J) := if (ix.symm j).2 = 0
    then reValue y ((bitsEquivFin b).symm (ix.symm j).1)
    else imValue y ((bitsEquivFin b).symm (ix.symm j).1)
  have hc : ∀ y : Qubits n,
      let u := fun j => signedValue (P₀.bit y ∘ regs j)
      safe (rword*2) u code ∧ ∀ j,
        -(2:ℤ)^(rword*2-1) ≤ value y j ∧
        run u code (reg j) = value y j+(2:ℤ)^(rword*2-1) := by
    intro y
    have H : (fun j => signedValue (P₀.bit y ∘ regs j)) =
        (fun j => if (inputs j).any y then (-1:ℤ) else 0) := funext (hinit y).2.2
    rw [H]
    refine ⟨(hsafe y).1,?_⟩
    intro j
    by_cases h : (ix.symm j).2 = 0
    · simpa only [reg,value,if_pos h] using ((hsafe y).2 ((bitsEquivFin b).symm (ix.symm j).1)).1
    · simpa only [reg,value,if_neg h] using ((hsafe y).2 ((bitsEquivFin b).symm (ix.symm j).1)).2
  obtain ⟨c,out,hwf,hcost,hread⟩ := lower_readout rword f hrword P₀ zero one regs code reg value
    (fun y => (hinit y).1) (fun y => (hinit y).2.1) hc
  let real (j : Qubits b) := out (ix (bitsEquivFin b j,0))
  let imag (j : Qubits b) := out (ix (bitsEquivFin b j,1))
  have hg : ((3*c.size+2*(J*(rword*2)):ℕ):ℝ) ≤ C'*((2:ℝ)^b/τ)^k' := by
    apply le_trans _ hgate
    rw [hsize] at hcost
    exact_mod_cast (show 3*c.size+2*(J*(rword*2)) ≤
      3*(3+64*(rword*2+1)^2*code.length)+2*((2^b*2)*(rword*2)) by dsimp [J,d]; omega)
  refine ⟨rword*2,f,J*(rword*2),c,real,imag,hwf,hg,by exact_mod_cast hwidth,
    kpow,A,jmax,R,hp,?_,hR,hstat⟩
  intro y
  obtain ⟨hself,hmax,he⟩ := ha y
  refine ⟨hself,hmax,?_⟩
  have re (i : Qubits b) : fpVal (rword*2) f (c.eval y ∘ real i) = (reValue y i:ℝ)/(2:ℝ)^f := by
    simpa only [real,value,Equiv.symm_apply_apply,eq_self,if_true] using
      hread y (ix (bitsEquivFin b i,0))
  have im (i : Qubits b) : fpVal (rword*2) f (c.eval y ∘ imag i) = (imValue y i:ℝ)/(2:ℝ)^f := by
    have ne : (1:Fin 2) ≠ 0 := by decide
    simpa only [imag,value,Equiv.symm_apply_apply,if_neg ne] using
      hread y (ix (bitsEquivFin b i,1))
  simp_rw [re,im]
  push_cast
  simpa using he
