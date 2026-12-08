-- Prove2me | solution 1 for HKOT23.success_requires_positive_output_width
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:11:52.578079+00:00
-- url     : https://prove2.me/submissions/e268d415-9993-4a00-8f45-6909536f4f23

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership HKOT23 InnerProductSpace

theorem solution {b m : ℕ} (hb : 1 ≤ b) (P : PureTomography b m)
    (τ : ℝ) (hτ : τ < 1)
    (hP : ∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 → 0 < P.success u τ) :
    0 < P.width := by
  classical
  by_contra! h
  have hw : P.width = 0 := by omega
  letI : IsEmpty (Fin P.width) := ⟨fun i => by have hi := i.isLt; omega⟩
  let k₀ : Qubits b := fun _ => false
  let k₁ : Qubits b := fun _ => true
  have h01 : k₀ ≠ k₁ := by
    intro H
    have H' := congrFun H ⟨0,hb⟩
    cases H'
  let v : EuclideanSpace ℂ (Qubits b) := ket k₀ - ket k₁
  have hv : v ≠ 0 := by
    intro H
    have H' := congrArg (fun u : EuclideanSpace ℂ (Qubits b) => u k₀) H
    simp [v,ket,PiLp.single_apply,h01,Ne.symm h01] at H'
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp [u,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he (z : Qubits (P.seedBits+m*b+P.workspace)) (i j : Qubits b) :
      P.estimate z i = P.estimate z j := by
    have hr (k : Qubits b) : bitsToNat (z ∘ P.realWires k) = 0 := by
      unfold bitsToNat
      rw [Finset.sum_of_isEmpty]
    have hi (k : Qubits b) : bitsToNat (z ∘ P.imagWires k) = 0 := by
      unfold bitsToNat
      rw [Finset.sum_of_isEmpty]
    simp [PureTomography.estimate, PureTomography.rawEstimate, readFp,fpVal,hr,hi]
  have hinner (z : Qubits (P.seedBits+m*b+P.workspace)) : inner ℂ u (P.estimate z) = 0 := by
    have H (k : Qubits b) : inner ℂ (ket k) (P.estimate z) = P.estimate z k := by
      simp [ket, PiLp.inner_apply, PiLp.single_apply, Finset.sum_ite_eq', eq_comm]
    simp [u,v, real_inner_smul_left,inner_sub_left,H,he z k₀ k₁]
  obtain H := hP u hu
  have hfalse (z : Qubits (P.seedBits+m*b+P.workspace)) :
      ¬ (‖P.estimate z‖=1 ∧ 1-τ ≤ ‖inner ℂ u (P.estimate z)‖) := by
    simp only [hinner,norm_zero,not_and]
    intro _
    linarith
  unfold PureTomography.success PureTomography.probability at H
  simp only [hfalse, if_false,Finset.sum_const_zero,mul_zero,lt_irrefl] at H
