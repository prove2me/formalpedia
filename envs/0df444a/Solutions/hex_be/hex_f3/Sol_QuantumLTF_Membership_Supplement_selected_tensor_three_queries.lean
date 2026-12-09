-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.selected_tensor_three_queries
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:04.542617+00:00
-- url     : https://prove2.me/submissions/c55f1e80-a7db-45d2-a703-a27b523a23bd

import Mathlib
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Theorems.hex_36.hex_71.Thm_QuantumLTF_Membership_Supplement_embedded_tensor_factor_action
import Theorems.hex_f0.hex_ca.Thm_QuantumLTF_Membership_Supplement_clean_three_query_amplitudes

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix QAlgorithms QuantumLTF.Example QuantumLTF.Membership.Supplement Thm410Router

theorem solution {a b m n q : ℕ} (e : Fin a ↪ Fin m) (d : Fin b ↪ Fin m)
    (Q : Fin 3 → Fin (n*q+1) ↪ Fin m)
    (hED : ∀ i, d i ∉ Set.range e)
    (hQE : ∀ j i, Q j i ∉ Set.range e) (hQD : ∀ j i, Q j i ∉ Set.range d)
    (hQQ : ∀ j k, j ≠ k → ∀ i, Q j i ∉ Set.range (Q k))
    (V : Matrix (Qubits a) (Qubits a) ℂ)
    (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ)
    (w : EuclideanSpace ℝ (Fin n)) (hw : IsQEX (q:=q) w U)
    (ψ : EuclideanSpace ℂ (Qubits a)) (α : Qubits b → ℂ) :
    let clean (y : Qubits m) := ∀ i, i ∉ Set.range e → i ∉ Set.range d → y i = false
    let cleanQ (y : Qubits m) := ∀ i, i ∉ Set.range e → i ∉ Set.range d →
      (∀ j, i ∉ Set.range (Q j)) → y i = false
    let input : EuclideanSpace ℂ (Qubits m) := WithLp.toLp 2 fun y =>
      if clean y then ψ (y ∘ e)*α (y ∘ d) else 0
    ∀ y, act (embedOp U (Q 2)*embedOp U (Q 1)*embedOp U (Q 0)*embedOp V e) input y =
      if cleanQ y then act V ψ (y ∘ e)*α (y ∘ d)*(∏ j, qexKet (q:=q) w (y ∘ Q j)) else 0 := by
  classical
  intro clean cleanQ input y
  let ψV := act (embedOp V e) input
  have actV (z : Qubits m) : ψV z = if clean z then act V ψ (z ∘ e)*α (z ∘ d) else 0 :=
    embedded_tensor_factor_action e d hED V ψ α z
  have hz (z : Qubits m) (j : Fin 3) (hz : z ∘ Q j ≠ fun _ => false) : ψV z=0 := by
    rw [actV,if_neg]
    intro H
    exact hz (funext fun i => H _ (hQE j i) (hQD j i))
  have Act (A B : Matrix (Qubits m) (Qubits m) ℂ) :
      act (A*B) input = act A (act B input) := by
    simp [act,Matrix.mulVec_mulVec]
  rw [Act]
  rw [clean_three_query_amplitudes w U hw Q hQQ ψV hz y]
  let clear (z : Qubits m) (j : Fin 3) := updateOn (Q j) z (fun _ => false)
  let z := clear (clear (clear y 2) 1) 0
  have passive (j : Fin 3) (z : Qubits m) (i : Fin m) (hi : i ∉ Set.range (Q j)) :
      clear z j i = z i := updateOn_apply_not_mem _ _ _ hi
  have live (j : Fin 3) (z : Qubits m) (i : Fin (n*q+1)) : clear z j (Q j i) = false :=
    updateOn_apply_emb _ _ _ _
  have noQ (i : Fin m) (h : ∀ j, i ∉ Set.range (Q j)) : z i = y i := by
    dsimp only [z]
    rw [passive 0 _ _ (h 0),passive 1 _ _ (h 1),passive 2 _ _ (h 2)]
  have someQ (j : Fin 3) (i : Fin (n*q+1)) : z (Q j i) = false := by
    dsimp only [z]
    fin_cases j
    · exact live _ _ _
    · change clear (clear (clear y 2) 1) 0 (Q 1 i) = false
      rw [passive 0 _ _ (hQQ 1 0 (by decide) i)]
      exact live _ _ _
    · change clear (clear (clear y 2) 1) 0 (Q 2 i) = false
      rw [passive 0 _ _ (hQQ 2 0 (by decide) i),passive 1 _ _ (hQQ 2 1 (by decide) i)]
      exact live _ _ _
  have hC : clean z ↔ cleanQ y := by
    constructor
    · intro H i hi hd hq
      rw [← noQ i hq]
      exact H i hi hd
    · intro H i hi hd
      by_cases hq : ∀ j, i ∉ Set.range (Q j)
      · rw [noQ i hq]
        exact H i hi hd hq
      · push Not at hq
        obtain ⟨j,l,rfl⟩ := hq
        exact someQ j l
  have he (i : Fin a) (j : Fin 3) : e i ∉ Set.range (Q j) := by
    rintro ⟨l,h⟩
    exact hQE j l ⟨i,h.symm⟩
  have hd (i : Fin b) (j : Fin 3) : d i ∉ Set.range (Q j) := by
    rintro ⟨l,h⟩
    exact hQD j l ⟨i,h.symm⟩
  have hze : z ∘ e = y ∘ e := funext (fun i => noQ _ (he i))
  have hzd : z ∘ d = y ∘ d := funext (fun i => noQ _ (hd i))
  change (∏ j, qexKet (q:=q) w (y ∘ Q j))*ψV z = _
  rw [actV]
  by_cases H : cleanQ y
  · rw [if_pos (hC.mpr H),if_pos H,hze,hzd]
    ring
  · rw [if_neg (mt hC.mp H),if_neg H,mul_zero]
