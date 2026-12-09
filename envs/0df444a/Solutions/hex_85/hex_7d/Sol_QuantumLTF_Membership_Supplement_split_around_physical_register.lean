-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.split_around_physical_register
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:38.638915+00:00
-- url     : https://prove2.me/submissions/a85c258d-c2ba-43f8-a9b4-f533cd8208cd

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem solution {a b : ℕ} (e : Fin a ↪ Fin b) :
    ∃ R : Qubits b ≃ (({i : Fin b // i ∉ Set.range e} → Bool) × Qubits a),
      (∀ y i, (R y).1 i = y i.1) ∧ (∀ y, (R y).2 = y ∘ e) ∧
      ∀ R' : Qubits b ≃ (({i : Fin b // i ∉ Set.range e} → Bool) × Qubits a),
        (∀ y i, (R' y).1 i = y i.1) → (∀ y, (R' y).2 = y ∘ e) → R' = R := by
  classical
  let f (y : Qubits b) : ({i : Fin b // i ∉ Set.range e} → Bool) × Qubits a :=
    (fun i => y i.1,y ∘ e)
  let inv (q : ({i : Fin b // i ∉ Set.range e} → Bool) × Qubits a) (i : Fin b) : Bool :=
    if h : i ∈ Set.range e then q.2 (Classical.choose h) else q.1 ⟨i,h⟩
  let R : Qubits b ≃ (({i : Fin b // i ∉ Set.range e} → Bool) × Qubits a) :=
    ⟨f,inv,by
      intro y
      funext i
      by_cases h : i ∈ Set.range e
      · change (if h : i ∈ Set.range e then y (e (Classical.choose h)) else y i) = y i
        rw [dif_pos h,Classical.choose_spec h]
      · simp only [inv,dif_neg h,f],by
      intro q
      apply Prod.ext
      · funext i
        simp only [f,inv,dif_neg i.property]
      · funext i
        have h : e i ∈ Set.range e := ⟨i,rfl⟩
        have E : Classical.choose h = i := e.injective (Classical.choose_spec h)
        simp only [f,inv,Function.comp_apply,dif_pos h,E]⟩
  refine ⟨R,fun _ _ => rfl,fun _ => rfl,?_⟩
  intro R' h1 h2
  apply Equiv.ext
  intro y
  exact Prod.ext (funext (h1 y)) (h2 y)
