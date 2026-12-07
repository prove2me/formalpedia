-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_clock_register_embedding
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T21:34:59.361702+00:00
-- url     : https://prove2.me/submissions/7634fab5-6a70-4177-b63f-1bba81392f54

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private def clockWire (q a : ℕ) : Fin q ↪ Fin (q+(q+a)) :=
  (Fin.castAddEmb a).trans ⟨Fin.natAdd q,Fin.natAdd_injective (q+a) q⟩

private def threeRegisters (q a : ℕ) : (Qubits q×Qubits q×Qubits a) ≃ Qubits (q+(q+a)) where
  toFun p := Fin.append p.1 (Fin.append p.2.1 p.2.2)
  invFun z := (z ∘ Fin.castAddEmb (q+a),
    (fun j => z (clockWire q a j)), fun j => z (Fin.natAdd q (Fin.natAdd q j)))
  left_inv p := by
    rcases p with ⟨x,u,w⟩
    ext j <;> simp [clockWire,Function.comp_def,Fin.append_left,Fin.append_right]
  right_inv z := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Fin.append_left _ _ _
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp [clockWire,Fin.append_left,Fin.append_right]
      · simp only [Fin.append_right]

private theorem map_unitary {n m : ℕ} (e : Fin n ↪ Fin m) (f : Circuit gates12 n) :
    Circuit.unitary (f.map (Thm49Primitives.GateApp.mapWires e)) = embedOp f.unitary e := by
  induction f with
  | nil => simp [Circuit.unitary,embedOp_one]
  | cons g f ih =>
    simp only [List.map_cons,circuit_unitary_cons]
    rw [ih,embedOp_mul,embedOp_embedOp]
    rfl

private theorem entry (q a : ℕ) (A : Matrix (Qubits q) (Qubits q) ℂ)
    (x u x' u' : Qubits q) (w w' : Qubits a) :
    embedOp A (clockWire q a) (Fin.append x (Fin.append u w)) (Fin.append x' (Fin.append u' w')) =
      if x = x' ∧ w = w' then A u u' else 0 := by
  classical
  let e := clockWire q a
  let y := Fin.append x (Fin.append u w)
  let z := Fin.append x' (Fin.append u' w')
  have hy : y ∘ e = u := by funext j; simp [y,e,clockWire,Function.comp_def,Fin.append_right,Fin.append_left]
  have hz : z ∘ e = u' := by funext j; simp [z,e,clockWire,Function.comp_def,Fin.append_right,Fin.append_left]
  have hleft (j : Fin q) : (Fin.castAdd (q+a) j) ∉ Set.range e := by
    rintro ⟨k,h⟩
    have H := congrArg Fin.val h
    change q+k.val = j.val at H
    omega
  have hright (j : Fin a) : Fin.natAdd q (Fin.natAdd q j) ∉ Set.range e := by
    rintro ⟨k,h⟩
    have H := congrArg Fin.val h
    change q+k.val = q + (q + j.val) at H
    omega
  have hoff : (∀ i ∉ Set.range e, y i = z i) ↔ x = x' ∧ w = w' := by
    constructor
    · intro h
      constructor
      · funext j
        simpa [y,z,Fin.append_left] using h (Fin.castAdd (q+a) j) (hleft j)
      · funext j
        simpa [y,z,Fin.append_right] using h (Fin.natAdd q (Fin.natAdd q j)) (hright j)
    · rintro ⟨rfl,rfl⟩ i
      refine Fin.addCases (fun j _ => ?_) (fun j => ?_) i
      · simp [y,z,Fin.append_left]
      · refine Fin.addCases (fun k hk => ?_) (fun k _ => ?_) j
        · exact (hk ⟨k,rfl⟩).elim
        · simp [y,z,Fin.append_right]
  change embedOp A e y z = _
  simp only [embedOp,Matrix.of_apply,hoff,hy,hz]

theorem solution (q a : ℕ) (D : Circuit gates12 q) :
    ∃ C : Circuit gates12 (q+(q+a)), C.size = D.size ∧
      ∀ (ψ : Qubits q → Qubits a → ℂ) (v : EuclideanSpace ℂ (Qubits q))
        (x u : Qubits q) (w : Qubits a),
        act C.unitary (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
          ψ (z ∘ Fin.castAddEmb (q+a)) (fun j => z (Fin.natAdd q (Fin.natAdd q j))) *
            v (fun j => z (Fin.natAdd q (j.castAdd a))))
          (Fin.append x (Fin.append u w)) =
        ψ x w * act D.unitary v u := by
  classical
  let C := D.map (Thm49Primitives.GateApp.mapWires (clockWire q a))
  refine ⟨C,by simp [C,Circuit.size],?_⟩
  intro ψ v x u w
  rw [show Circuit.unitary C = embedOp D.unitary (clockWire q a) from map_unitary _ _]
  let e := threeRegisters q a
  let y := e (x,u,w)
  let V (z : Qubits (q+(q+a))) :=
    ψ (z ∘ Fin.castAddEmb (q+a)) (fun j => z (Fin.natAdd q (Fin.natAdd q j))) *
      v (fun j => z (Fin.natAdd q (j.castAdd a)))
  change (∑ z, embedOp D.unitary (clockWire q a) y z * V z) = ψ x w * act D.unitary v u
  rw [← Equiv.sum_comp e (fun z => embedOp D.unitary (clockWire q a) y z * V z),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type_right]
  have hterm (x' u' : Qubits q) (w' : Qubits a) :
      embedOp D.unitary (clockWire q a) y (e (x',u',w')) * V (e (x',u',w')) =
        if x = x' ∧ w = w' then D.unitary u u' * (ψ x' w' *v u') else 0 := by
    change embedOp D.unitary (clockWire q a) (Fin.append x (Fin.append u w))
      (Fin.append x' (Fin.append u' w')) * V (e (x',u',w')) = _
    rw [entry]
    have hV : V (e (x',u',w')) = ψ x' w'*v u' := by
      have h₁ : Fin.append x' (Fin.append u' w') ∘ Fin.castAddEmb (q+a) = x' := by
        funext j
        exact Fin.append_left _ _ _
      unfold V
      change ψ (Fin.append x' (Fin.append u' w') ∘ Fin.castAddEmb (q+a)) _ * v _ = _
      have h₂ : (fun j : Fin a => e (x',u',w') (Fin.natAdd q (Fin.natAdd q j))) = w' := by
        funext j
        change Fin.append x' (Fin.append u' w') (Fin.natAdd q (Fin.natAdd q j)) = _
        simp only [Fin.append_right]
      have h₃ : (fun j : Fin q => e (x',u',w') (Fin.natAdd q (j.castAdd a))) = u' := by
        funext j
        change Fin.append x' (Fin.append u' w') (Fin.natAdd q (j.castAdd a)) = _
        simp only [Fin.append_right,Fin.append_left]
      rw [h₁,h₂,h₃]
    rw [hV]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single x]
  · simp only [true_and]
    rw [Finset.sum_eq_single w]
    · simp only [if_pos rfl]
      change (∑ u' : Qubits q, D.unitary u u' * (ψ x w * v u')) =
        ψ x w*(∑ u' : Qubits q, D.unitary u u' * v u')
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · intro w' _ hh
      simp [Ne.symm hh]
    · simp
  · intro x' _ hh
    simp [Ne.symm hh]
  · simp
