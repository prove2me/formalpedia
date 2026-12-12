-- Prove2me | solution 1 for HKOT23.FiniteSampler.single_local_gate_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:26:03.438703+00:00
-- url     : https://prove2.me/submissions/9c43a3f9-7369-4d3d-a477-d211ccb70b77

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix Thm49Primitives

private theorem positive_arity {b q : ℕ} (h₁ : 1 ≤ q) (h₂ : q ≤ 2)
    (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ) :
    ∃ C : Circuit gates12 b, C.size ≤ 1 ∧ C.unitary = embedOp A.val e := by
  let g : Gate := ⟨q,A.val⟩
  let app : GateApp gates12 b := ⟨g,⟨A.property,h₁,h₂⟩,e⟩
  refine ⟨[app],by simp [Circuit.size],?_⟩
  simp [Circuit.unitary,app,g]

theorem solution {b q : ℕ} (hb : 1 ≤ b) (hq : q ≤ 2)
    (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ) :
    ∃ C : Circuit gates12 b, C.size ≤ 1 ∧ C.unitary = embedOp A.val e := by
  by_cases h : q=0
  · subst q
    let a : Fin 0 ↪ Fin 1 := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
    let f : Fin 1 ↪ Fin b := Fin.castLEEmb hb
    let B : Matrix.unitaryGroup (Qubits 1) ℂ :=
      ⟨embedOp A.val a,embedOp_mem_unitaryGroup A.property a⟩
    obtain ⟨C,hC,hU⟩ := positive_arity (by decide) (by decide) f B
    refine ⟨C,hC,?_⟩
    rw [hU,show B.val = embedOp A.val a from rfl,embedOp_embedOp]
    have H : a.trans f=e := by ext i; exact Fin.elim0 i
    rw [H]
  · exact positive_arity (by omega) hq e A
