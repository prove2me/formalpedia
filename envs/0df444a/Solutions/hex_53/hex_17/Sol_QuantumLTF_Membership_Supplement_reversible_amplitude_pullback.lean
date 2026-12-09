-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.reversible_amplitude_pullback
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:17:47.738575+00:00
-- url     : https://prove2.me/submissions/802b5827-8e3e-4177-a545-135e35e59010

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix

private theorem ket_entry {m : ℕ} (U : Matrix (Qubits m) (Qubits m) ℂ) (z y : Qubits m) :
    act U (ket z) y = U y z := by
  simp [act,ket,PiLp.single_apply,Matrix.mulVec,dotProduct,Fintype.sum_ite_eq']

theorem solution {m : ℕ} (U : Matrix (Qubits m) (Qubits m) ℂ) (perm : Equiv.Perm (Qubits m))
    (hperm : ∀ z, act U (ket z) = ket (perm z))
    (ψ : EuclideanSpace ℂ (Qubits m)) (y : Qubits m) :
    act U ψ y = ψ (perm.symm y) := by
  classical
  have E (z : Qubits m) : U y z = if z = perm.symm y then 1 else 0 := by
    have H := congrFun (congrArg WithLp.ofLp (hperm z)) y
    change act U (ket z) y = ket (perm z) y at H
    rw [ket_entry] at H
    have h : (z = perm.symm y) ↔ perm z = y := by
      constructor
      · intro hv; simpa [hv]
      · intro hv; rw [← hv,Equiv.symm_apply_apply]
    simpa [ket,PiLp.single_apply,h,eq_comm] using H
  change ∑ z, U y z * ψ z = _
  rw [Finset.sum_eq_single (perm.symm y)]
  · simp [E]
  · intro j _ hj
    simp [E,hj]
  · simp
