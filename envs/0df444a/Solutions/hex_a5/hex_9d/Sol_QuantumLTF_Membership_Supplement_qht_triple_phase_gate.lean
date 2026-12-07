-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_triple_phase_gate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:34:52.981847+00:00
-- url     : https://prove2.me/submissions/a64cdb98-a594-482a-8805-5d3d78973bce

import Mathlib
import Definitions.hex_4f.hex_db.Def_Section5Verified_Section5QuadraticPhase
import Definitions.hex_77.hex_61.Def_Section5Verified_Section5QFTFoundation
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_f1.hex_b7.Thm_SolQFTCircuitExact_embedOp_diagonal

open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private def clockCnotPerm {n : ℕ} (x y : Fin n) (hxy : x ≠ y) : Equiv.Perm (Qubits n) where
  toFun z i := if i = y then Bool.xor (z x) (z y) else z i
  invFun z i := if i = y then Bool.xor (z x) (z y) else z i
  left_inv z := by
    funext i
    by_cases hi : i = y
    · subst i; have hx : ∀ a b : Bool, Bool.xor a (Bool.xor a b) = b := by decide
      simp [hxy,hx]
    · simp [hi]
  right_inv z := by
    funext i
    by_cases hi : i = y
    · subst i; have hx : ∀ a b : Bool, Bool.xor a (Bool.xor a b) = b := by decide
      simp [hxy,hx]
    · simp [hi]

private theorem flip_equiv_symm {n : ℕ} (x y : Fin n) (hxy : x ≠ y) :
    (clockCnotPerm x y hxy).symm = clockCnotPerm x y hxy := by
  ext z i
  rfl

private theorem flip_entry {n : ℕ} (x y : Fin n) (hxy : x ≠ y) (r s : Qubits n) :
    (clockCnotPerm x y hxy).permMatrix ℂ r s = if clockCnotPerm x y hxy r = s then 1 else 0 := by
  classical
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private def X : GateApp gates12 3 where
  gate := ⟨2,(clockCnotPerm (0 : Fin 2) 1 (by decide)).permMatrix ℂ⟩
  mem := by
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,by decide,by decide⟩
    let e := clockCnotPerm (0 : Fin 2) 1 (by decide)
    change e.permMatrix ℂ * (e.permMatrix ℂ).conjTranspose = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  wires := SolQFTCircuitExact.wire2 1 2 (by decide)

private def σ : Equiv.Perm (Qubits 3) := clockCnotPerm 1 2 (by decide)

private theorem X_unitary : Circuit.unitary [X] = σ.permMatrix ℂ := by
  classical
  ext r s
  simp only [circuit_unitary_cons,circuit_unitary_nil,one_mul]
  unfold σ
  rw [flip_entry]
  let e := SolQFTCircuitExact.wire2 (1 : Fin 3) 2 (by decide)
  change (if ∀ i, i ∉ Set.range e → r i = s i then
      (clockCnotPerm (0 : Fin 2) 1 (by decide)).permMatrix ℂ (r ∘ e) (s ∘ e) else 0) = _
  have e0 : e 0 = 1 := rfl
  have e1 : e 1 = 2 := rfl
  have hout : (∀ i, i ∉ Set.range e → r i = s i) ↔ r 0 = s 0 := by
    constructor
    · intro h
      apply h 0
      rintro ⟨i,hi⟩
      fin_cases i <;> simp [e0,e1] at hi
    · intro h i hi
      fin_cases i
      · exact h
      · exact (hi ⟨0,e0⟩).elim
      · exact (hi ⟨1,e1⟩).elim
  simp only [hout,flip_entry]
  have hins : (clockCnotPerm (0 : Fin 2) 1 (by decide) (r ∘ e) = s ∘ e) ↔
      r 1 = s 1 ∧ (Bool.xor (r 1) (r 2)) = s 2 := by
    rw [funext_iff,Fin.forall_fin_two]
    simp [clockCnotPerm,e0,e1,Function.comp_def]
  have hfull : clockCnotPerm (1 : Fin 3) 2 (by decide) r = s ↔
      r 0 = s 0 ∧ r 1 = s 1 ∧ (Bool.xor (r 1) (r 2)) = s 2 := by
    rw [funext_iff]
    constructor
    · intro h
      exact ⟨by simpa [clockCnotPerm] using h 0, by simpa [clockCnotPerm] using h 1, by simpa [clockCnotPerm] using h 2⟩
    · rintro ⟨h0,h1,h2⟩ i
      fin_cases i
      · simpa [clockCnotPerm] using h0
      · simpa [clockCnotPerm] using h1
      · simpa [clockCnotPerm] using h2
  simp only [hins,hfull]
  by_cases h : r 0 = s 0 <;> simp [h]

private theorem pair_unitary (i j : Fin 3) (h : i ≠ j) (t : ℝ) :
    Circuit.unitary [section5_pair_phase_gate i j h t] =
      Matrix.diagonal (fun z : Qubits 3 => section5_phase (if z i && z j then t else 0)) := by
  simp only [circuit_unitary_cons,circuit_unitary_nil,one_mul]
  let e : Fin 2 ↪ Fin 3 := (section5_pair_phase_gate i j h t).wires
  change embedOp (Matrix.diagonal (fun z : Qubits 2 => section5_phase
    (if z 0 && z 1 then t else 0))) e = _
  exact SolQFTCircuitExact.embedOp_diagonal _ e

private theorem sandwich (f : Qubits 3 → ℂ) :
    σ.permMatrix ℂ * Matrix.diagonal f * σ.permMatrix ℂ =
      Matrix.diagonal (fun z => f (σ z)) := by
  classical
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
  · rw [Matrix.mul_diagonal]
    simp only [σ,flip_entry, if_pos rfl, one_mul]
    rw [show clockCnotPerm (1 : Fin 3) 2 (by decide) (clockCnotPerm 1 2 (by decide) r) = r from
      (clockCnotPerm 1 2 (by decide)).left_inv r, Matrix.diagonal_apply]
    by_cases h : r = s <;> simp [h]
  · intro j hj hjne
    rw [Matrix.mul_diagonal]
    simp only [σ,flip_entry] at hjne ⊢
    rw [if_neg (Ne.symm hjne), zero_mul, zero_mul]
  · simp

theorem solution (t : ℝ) :
    ∃ c : Circuit gates12 3, c.size ≤ 5 ∧
      c.unitary = Matrix.diagonal (fun z : Qubits 3 =>
        section5_phase (if z 0 && z 1 && z 2 then t else 0)) := by
  let C₁ := [section5_pair_phase_gate (0 : Fin 3) 1 (by decide) (t/2)]
  let C₂ := [section5_pair_phase_gate (0 : Fin 3) 2 (by decide) (t/2)]
  let C₃ := [section5_pair_phase_gate (0 : Fin 3) 2 (by decide) (-t/2)]
  refine ⟨C₁++C₂++(([X]++C₃)++[X]),by simp [Circuit.size,C₁,C₂,C₃],?_⟩
  rw [circuit_unitary_append,circuit_unitary_append,circuit_unitary_append,circuit_unitary_append,
    X_unitary, show Circuit.unitary C₁ = _ from pair_unitary 0 1 (by decide) _,
    show Circuit.unitary C₂ = _ from pair_unitary 0 2 (by decide) _,
    show Circuit.unitary C₃ = _ from pair_unitary 0 2 (by decide) _,
    ← mul_assoc (σ.permMatrix ℂ) (Matrix.diagonal _) (σ.permMatrix ℂ),
    sandwich,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext z y
  by_cases h : z = y
  · subst y
    simp only [Matrix.diagonal_apply_eq, Pi.mul_apply]
    have hσ0 : σ z 0 = z 0 := rfl
    have hσ2 : σ z 2 = (Bool.xor (z 1) (z 2)) := rfl
    rw [hσ0,hσ2]
    have hadd (a b : ℝ) : section5_phase a * section5_phase b = section5_phase (a+b) := by
      unfold section5_phase
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [hadd,hadd]
    congr 1
    cases z 0 <;> cases z 1 <;> cases z 2 <;> simp <;> ring
  · simp [Matrix.diagonal_apply_ne _ h]
