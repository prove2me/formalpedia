-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_controlled_oscillator_chirp
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:34:53.653123+00:00
-- url     : https://prove2.me/submissions/e9a0ca26-6fc9-4824-9f05-c77d4306b2f1

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Theorems.hex_6b.hex_7f.Thm_section5_elementary_centered_qft
import Theorems.hex_33.hex_14.Thm_QuantumLTF_Membership_Supplement_qht_controlled_position_chirp

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example
open Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private def splitLast (q : ℕ) : Qubits (q+1) ≃ Qubits q × Bool where
  toFun z := (Fin.init z,z (Fin.last q))
  invFun v := Fin.snoc (α := fun _ => Bool) v.1 v.2
  left_inv z := Fin.snoc_init_self z
  right_inv v := by
    rcases v with ⟨z,b⟩
    simp

private def asBlocks {q : ℕ} (a : Bool → Matrix (Qubits q) (Qubits q) ℂ) :
    Matrix (Qubits (q+1)) (Qubits (q+1)) ℂ :=
  (Matrix.blockDiagonal a).submatrix (splitLast q) (splitLast q)

private theorem block_mul {q : ℕ} (a b : Bool → Matrix (Qubits q) (Qubits q) ℂ) :
    asBlocks a * asBlocks b = asBlocks (fun x => a x*b x) := by
  unfold asBlocks
  rw [Matrix.submatrix_mul_equiv _ _ _ (splitLast q) _,← Matrix.blockDiagonal_mul]

private theorem map_unitary {n m : ℕ} (e : Fin n ↪ Fin m) (f : Circuit gates12 n) :
    Circuit.unitary (f.map (Thm49Primitives.GateApp.mapWires e)) = embedOp f.unitary e := by
  induction f with
  | nil => simp [Circuit.unitary,embedOp_one]
  | cons g f ih =>
    simp only [List.map_cons,circuit_unitary_cons]
    rw [ih,embedOp_mul,embedOp_embedOp]
    rfl

private theorem lift_is_block {q : ℕ} (a : Matrix (Qubits q) (Qubits q) ℂ) :
    embedOp a Fin.castSuccEmb = asBlocks (fun _ => a) := by
  classical
  ext y z
  change (if ∀ i, i ∉ Set.range Fin.castSuccEmb → y i = z i
    then a (Fin.init y) (Fin.init z) else 0) =
    (if y (Fin.last q) = z (Fin.last q) then a (Fin.init y) (Fin.init z) else 0)
  have he : (∀ i, i ∉ Set.range (Fin.castSuccEmb : Fin q ↪ Fin (q+1)) → y i = z i) ↔
      y (Fin.last q) = z (Fin.last q) := by
    constructor
    · intro h
      exact h (Fin.last q) (fun ⟨i,hi⟩ => Fin.castSucc_ne_last i hi)
    · intro h i
      refine Fin.lastCases (fun _ => h) (fun j hj => ?_) i
      exact (hj ⟨j,rfl⟩).elim
  simp only [he]

private theorem control_position (q : ℕ) (t : ℝ) :
    Matrix.diagonal (fun z : Qubits (q+1) =>
        section5_phase (if z (Fin.last q) then t*(scalarGrid (Fin.init z))^2 else 0)) =
    asBlocks (fun i => if i then section5_position_chirp q t else 1) := by
  classical
  ext y z
  change Matrix.diagonal _ y z =
    (if y (Fin.last q) = z (Fin.last q) then
      (if y (Fin.last q) then section5_position_chirp q t else 1) (Fin.init y) (Fin.init z)
    else 0)
  by_cases h : y = z
  · subst z
    cases hp : y (Fin.last q) <;> simp [hp,section5_position_chirp,section5_phase]
  · have H (hs : y (Fin.last q) = z (Fin.last q)) : Fin.init y ≠ Fin.init z := by
      intro hi
      apply h
      exact (splitLast q).injective (Prod.ext hi hs)
    rw [Matrix.diagonal_apply_ne _ h]
    by_cases hs : y (Fin.last q) = z (Fin.last q)
    · cases hp : y (Fin.last q) <;>
        simp [hs,hp,section5_position_chirp,Matrix.diagonal_apply_ne _ (H hs),
          Matrix.one_apply_ne (H hs)]
    · simp [hs]

private theorem adj_eq {n : ℕ} (C : Circuit gates12 n) :
    Circuit.unitary (C.reverse.map Thm49Primitives.GateApp.adj) = star C.unitary := by
  induction C with
  | nil => simp [Circuit.unitary]
  | cons G C ih =>
    rw [List.reverse_cons,List.map_append,circuit_unitary_append,ih]
    simp [circuit_unitary_cons,Circuit.unitary,Thm49Primitives.GateApp.adj,embedOp_star]

theorem solution (q : ℕ) (hq : 0 < q) (a b : ℝ) :
    ∃ c : Circuit gates12 (q+1), c.size ≤ 19*q^2+11*q+7 ∧
      ∀ y z : Qubits (q+1),
        c.unitary y z = if y (Fin.last q) = z (Fin.last q) then
          if y (Fin.last q) then
            section5_oscillator_chirps q a b (Fin.init y) (Fin.init z)
          else (1 : Matrix (Qubits q) (Qubits q) ℂ) (Fin.init y) (Fin.init z)
        else 0 := by
  obtain ⟨F,hF,hFu⟩ := section5_elementary_centered_qft q hq
  let I : Circuit gates12 q := F.reverse.map Thm49Primitives.GateApp.adj
  let FL : Circuit gates12 (q+1) := F.map (Thm49Primitives.GateApp.mapWires Fin.castSuccEmb)
  let IL : Circuit gates12 (q+1) := I.map (Thm49Primitives.GateApp.mapWires Fin.castSuccEmb)
  let U := section5_centered_fourier q
  have he : star U * U = 1 := by
    change star (section5_centered_fourier q) * section5_centered_fourier q = 1
    rw [← hFu]
    exact Matrix.mem_unitaryGroup_iff'.mp (circuit_unitary_mem_unitaryGroup F)
  have hfl : FL.unitary = asBlocks (fun _ => U) := by
    rw [show FL.unitary = embedOp F.unitary Fin.castSuccEmb from map_unitary _ _,
      hFu,lift_is_block]
  have hil : IL.unitary = asBlocks (fun _ => star U) := by
    rw [show IL.unitary = embedOp I.unitary Fin.castSuccEmb from map_unitary _ _,
      show I.unitary = star F.unitary from adj_eq F,hFu,lift_is_block]
  have hnf : FL.size = F.size := by simp [FL,Circuit.size]
  have hni : IL.size = F.size := by simp [IL,I,Circuit.size]
  obtain ⟨A,hA,hAu⟩ := qht_controlled_position_chirp q a
  obtain ⟨B,hB,hBu⟩ := qht_controlled_position_chirp q b
  rw [control_position] at hAu hBu
  let M := (FL ++ A) ++ IL
  have hMu : M.unitary = asBlocks (fun t => if t then section5_momentum_chirp q a else 1) := by
    dsimp [M]
    rw [circuit_unitary_append,circuit_unitary_append,hfl,hil,hAu,block_mul,block_mul]
    congr
    funext t
    cases t
    · simp [he]
    · simp [section5_momentum_chirp,U,mul_assoc]
  let C := (M ++ B) ++ M
  refine ⟨C,?_,?_⟩
  · have hsize : C.size = (FL.size + A.size + IL.size + B.size) +
        (FL.size + A.size + IL.size) := by simp [C,M,Circuit.size,add_assoc]
    rw [hsize,hnf,hni]
    omega
  · have H : C.unitary = asBlocks (fun t => if t then section5_oscillator_chirps q a b else 1) := by
      change Circuit.unitary ((M++B)++M) = _
      rw [circuit_unitary_append (M++B) M,circuit_unitary_append M B,hMu,hBu,block_mul,block_mul]
      congr
      funext t
      cases t <;> simp [section5_oscillator_chirps,mul_assoc]
    rw [H]
    intro y z
    unfold asBlocks
    rw [Matrix.submatrix_apply,Matrix.blockDiagonal_apply]
    change (if y (Fin.last q) = z (Fin.last q) then
      (if y (Fin.last q) then section5_oscillator_chirps q a b else 1) (Fin.init y) (Fin.init z)
      else 0) = _
    by_cases h : y (Fin.last q) = z (Fin.last q)
    · rw [if_pos h,if_pos h]
      cases y (Fin.last q) <;> rfl
    · rw [if_neg h,if_neg h]
