-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.embed_physical_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:56.047742+00:00
-- url     : https://prove2.me/submissions/66829fcd-5c0f-4717-94db-d78f79111024

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router

private def placeGate {S : Set Gate} {n m : ℕ} (e : Fin n ↪ Fin m)
    (g : GateApp S n) : GateApp S m := ⟨g.gate,g.mem,g.wires.trans e⟩

private theorem place_unitary {S : Set Gate} {n m : ℕ} (e : Fin n ↪ Fin m)
    (c : Circuit S n) : Circuit.unitary (c.map (placeGate e)) = embedOp c.unitary e := by
  induction c with
  | nil => change _ = _; simp [Circuit.unitary,embedOp_one]
  | cons g t ih =>
    rw [List.map_cons,circuit_unitary_cons,circuit_unitary_cons,ih,embedOp_mul]
    exact congrArg (fun M => embedOp (Circuit.unitary t) e * M) (embedOp_embedOp g.gate.mat g.wires e).symm

theorem solution {S : Set Gate} {n m : ℕ} (c : Circuit S n) (e : Fin n ↪ Fin m) :
    ∃ C : Circuit S m, C.size = c.size ∧
      C.unitary = embedOp c.unitary e ∧
      ∀ (f : Qubits n → Qubits n),
        (∀ x y, c.unitary y x = if y = f x then 1 else 0) →
        ∀ x y, C.unitary y x = if y = updateOn e x (f (x ∘ e)) then 1 else 0 := by
  classical
  refine ⟨c.map (placeGate e),by simp [Circuit.size],place_unitary e c,?_⟩
  intro f h x y
  rw [place_unitary]
  let z := updateOn e x (f (x ∘ e))
  have hz : z ∘ e = f (x ∘ e) := funext (fun i => updateOn_apply_emb _ _ _ _)
  have ho (i : Fin m) (hi : i ∉ Set.range e) : z i = x i := updateOn_apply_not_mem _ _ _ hi
  change embedOp c.unitary e y x = if y = z then 1 else 0
  by_cases hEq : y = z
  · subst y
    rw [embedOp,Matrix.of_apply,if_pos ho,h,hz,if_pos rfl,if_pos rfl]
  · rw [if_neg hEq]
    simp only [embedOp,Matrix.of_apply]
    split_ifs with hOutside
    · rw [h,if_neg]
      intro hInside
      apply hEq
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        exact (congrFun hInside j).trans (congrFun hz j).symm
      · exact (hOutside i hi).trans (ho i hi).symm
    · rfl
