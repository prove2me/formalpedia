-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.hadamard_then_data_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:34:42.371084+00:00
-- url     : https://prove2.me/submissions/0fbfcec1-26d0-4647-8e4c-ccc35baafcf1

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates


import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical
open Thm49Primitives
set_option maxHeartbeats 600000

private def label (N a : ℕ) : Fin (N+1+a) := (Fin.last N).castAdd a

private def dataEmb (N a : ℕ) : Fin (N+a) ↪ Fin (N+1+a) where
  toFun := Fin.addCases (fun i : Fin N => i.castSucc.castAdd a)
    (fun j : Fin a => Fin.natAdd (N+1) j)
  inj' := by
    intro x y
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) y
      · simp only [Fin.addCases_left]
        intro h
        have hval : i.val = j.val := congrArg (fun z : Fin (N+1+a) => z.val) h
        rw [Fin.ext hval]
      · simp only [Fin.addCases_left, Fin.addCases_right]
        intro h
        have hval : i.val = N+1+j.val := congrArg (fun z : Fin (N+1+a) => z.val) h
        omega
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) y
      · simp only [Fin.addCases_left, Fin.addCases_right]
        intro h
        have hval : N+1+i.val = j.val := congrArg (fun z : Fin (N+1+a) => z.val) h
        omega
      · simp only [Fin.addCases_right]
        intro h
        have hval : N+1+i.val = N+1+j.val := congrArg (fun z : Fin (N+1+a) => z.val) h
        have hij : i = j := Fin.ext (by omega)
        rw [hij]

@[simp] private lemma dataEmb_left {N a : ℕ} (i : Fin N) :
    dataEmb N a (i.castAdd a) = i.castSucc.castAdd a := by
  change Fin.addCases (motive := fun _ => Fin (N+1+a)) (fun k : Fin N => k.castSucc.castAdd a)
    (fun k : Fin a => Fin.natAdd (N+1) k) (i.castAdd a) = i.castSucc.castAdd a
  exact Fin.addCases_left i

@[simp] private lemma dataEmb_right {N a : ℕ} (j : Fin a) :
    dataEmb N a (Fin.natAdd N j) = Fin.natAdd (N+1) j := by
  change Fin.addCases (motive := fun _ => Fin (N+1+a)) (fun k : Fin N => k.castSucc.castAdd a)
    (fun k : Fin a => Fin.natAdd (N+1) k) (Fin.natAdd N j) = Fin.natAdd (N+1) j
  exact Fin.addCases_right j

private lemma dataEmb_ne {N a : ℕ} (i : Fin (N+a)) : dataEmb N a i ≠ label N a := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [dataEmb_left]
    intro h
    have hval : j.val = N := congrArg (fun z : Fin (N+1+a) => z.val) h
    omega
  · rw [dataEmb_right]
    intro h
    have hval : N+1+j.val = N := congrArg (fun z : Fin (N+1+a) => z.val) h
    omega

private lemma dataEmb_range {N a : ℕ} (k : Fin (N+1+a)) :
    k ∈ Set.range (dataEmb N a) ↔ k ≠ label N a := by
  constructor
  · rintro ⟨i,rfl⟩
    exact dataEmb_ne i
  · refine Fin.addCases (fun u => ?_) (fun j => ?_) k
    · refine Fin.lastCases ?_ (fun i => ?_) u
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨i.castAdd a, dataEmb_left i⟩
    · exact fun _ => ⟨Fin.natAdd N j, dataEmb_right j⟩

private def pack {N a : ℕ} (b : Bool) (x : Qubits (N+a)) : Qubits (N+1+a) :=
  Fin.append (Fin.snoc (α := fun _ => Bool) (x ∘ Fin.castAddEmb a) b)
    (fun j => x (Fin.natAdd N j))

@[simp] private lemma pack_label {N a : ℕ} (b : Bool) (x : Qubits (N+a)) :
    pack b x (label N a) = b := by simp [pack, label]

@[simp] private lemma pack_data {N a : ℕ} (b : Bool) (x : Qubits (N+a)) (i : Fin (N+a)) :
    pack b x (dataEmb N a i) = x i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pack]

private def labelSplit (N a : ℕ) : Qubits (N+1+a) ≃ Bool × Qubits (N+a) where
  toFun z := (z (label N a), z ∘ dataEmb N a)
  invFun p := pack p.1 p.2
  left_inv z := by
    funext j
    by_cases h : j = label N a
    · simp [h]
    · obtain ⟨i, rfl⟩ := (dataEmb_range j).mpr h
      simp
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp

private lemma pack_append {N a : ℕ} (b : Bool) (r : Qubits N) (s : Qubits a) :
    pack b (Fin.append r s) = Fin.append (Fin.snoc (α := fun _ => Bool) r b) s := by
  have hr : Fin.append r s ∘ Fin.castAddEmb a = r := by
    funext i
    exact Fin.append_left _ _ _
  have hs : (fun j => Fin.append r s (Fin.natAdd N j)) = s := by
    funext j
    exact Fin.append_right _ _ _
  simp only [pack, hr, hs]

private theorem fiber {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ β × α) (M : Matrix ι ι ℂ) (B : Matrix α α ℂ)
    (hM : ∀ i j, M i j = if (e i).1 = (e j).1 then B (e i).2 (e j).2 else 0)
    (v : EuclideanSpace ℂ ι) (b : β) (a : α) :
    act M v (e.symm (b,a)) = act B (WithLp.toLp 2 (fun a' => v (e.symm (b,a')))) a := by
  classical
  change (∑ j : ι, M (e.symm (b,a)) j * v j) = ∑ a' : α, B a a' * v (e.symm (b,a'))
  rw [← Equiv.sum_comp e.symm (fun j => M (e.symm (b,a)) j * v j), Fintype.sum_prod_type]
  simp only [hM, Equiv.apply_symm_apply]
  have hterm (b' : β) :
      (∑ a' : α, (if b = b' then B a a' else 0) * v (e.symm (b',a'))) =
        if b = b' then (∑ a' : α, B a a' * v (e.symm (b,a'))) else 0 := by
    by_cases h : b = b'
    · subst b'
      simp
    · simp [h]
  simp_rw [hterm]
  simp

private lemma mapped_unitary {m n : ℕ} (e : Fin m ↪ Fin n) (V : Circuit gates12 m) :
    Circuit.unitary (V.map (Thm49Primitives.GateApp.mapWires e)) =
      embedOp V.unitary e := by
  induction V with
  | nil => simp [Circuit.unitary, embedOp_one]
  | cons g c ih =>
    simp only [List.map_cons, circuit_unitary_cons]
    rw [ih, embedOp_mul, embedOp_embedOp]
    rfl

theorem solution (N a : ℕ) (V : Circuit gates12 (N+a)) :
    ∃ W : Circuit gates12 (N+1+a), W.size = V.size + 1 ∧
      ∀ (ψ : EuclideanSpace ℂ (Qubits (N+1+a))) (r : Qubits N) (b : Bool) (s : Qubits a),
        act W.unitary ψ (Fin.append (Fin.snoc (α := fun _ => Bool) r b) s) =
          act V.unitary (WithLp.toLp 2 fun x : Qubits (N+a) =>
            ∑ t : Bool, hadamard b t * ψ (Fin.append
              (Fin.snoc (α := fun _ => Bool) (x ∘ Fin.castAddEmb a) t)
              (fun j => x (Fin.natAdd N j)))) (Fin.append r s) := by
  classical
  let H := hadamardApp (label N a)
  let A := embedOp H.gate.mat H.wires
  let e := labelSplit N a
  let e' := e.trans (Equiv.prodComm _ _)
  have hdata (i j : Qubits (N+1+a)) :
      embedOp V.unitary (dataEmb N a) i j =
        if (e i).1 = (e j).1 then V.unitary (e i).2 (e j).2 else 0 := by
    have h : (∀ x, x ∉ Set.range (dataEmb N a) → i x = j x) ↔ (e i).1 = (e j).1 := by
      constructor
      · intro hh
        exact hh _ (fun hx => (dataEmb_range _).mp hx rfl)
      · intro hh x hx
        have he : x = label N a := Classical.byContradiction fun hn => hx ((dataEmb_range x).mpr hn)
        subst x
        exact hh
    by_cases he : (e i).1 = (e j).1
    · simp only [embedOp, Matrix.of_apply, if_pos he, if_pos (h.mpr he)]
      rfl
    · simp only [embedOp, Matrix.of_apply, if_neg he, if_neg (fun hi => he (h.mp hi))]
  have hlabel (i j : Qubits (N+1+a)) :
      A i j = if (e' i).1 = (e' j).1 then hadamard (e' i).2 (e' j).2 else 0 := by
    change embedOp (hadamardApp (label N a)).gate.mat (hadamardApp (label N a)).wires i j = _
    rw [hadamardApp, embedOp_gate1App_entry]
    have h : (∀ x, x ≠ label N a → i x = j x) ↔ (e' i).1 = (e' j).1 := by
      constructor
      · intro hh
        funext x
        exact hh _ (dataEmb_ne x)
      · intro hh x hx
        obtain ⟨k, rfl⟩ := (dataEmb_range x).mpr hx
        exact congrFun hh k
    by_cases he : (e' i).1 = (e' j).1
    · rw [if_pos he, if_pos (h.mpr he)]
      rfl
    · rw [if_neg he, if_neg (fun hi => he (h.mp hi))]
  refine ⟨H :: V.map (Thm49Primitives.GateApp.mapWires (dataEmb N a)), ?_, ?_⟩
  · simp [Circuit.size]
  · intro ψ r b s
    rw [circuit_unitary_cons, mapped_unitary, ← pack_append b r s]
    change act (embedOp V.unitary (dataEmb N a) * A) ψ (e.symm (b,Fin.append r s)) = _
    have hac : act (embedOp V.unitary (dataEmb N a) * A) ψ =
        act (embedOp V.unitary (dataEmb N a)) (act A ψ) :=
      congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec _ _ _).symm
    rw [hac, fiber e _ V.unitary (fun i j => by
      by_cases h : (e i).1 = (e j).1 <;> simpa only [h, if_true, if_false] using hdata i j)]
    have hvec :
        (WithLp.toLp 2 (fun x => act A ψ (e.symm (b,x))) : EuclideanSpace ℂ (Qubits (N+a))) =
          WithLp.toLp 2 (fun x => ∑ t : Bool, hadamard b t * ψ (pack t x)) := by
      ext x
      change act A ψ (e'.symm (x,b)) = _
      exact fiber e' A hadamard (fun i j => by
        by_cases h : (e' i).1 = (e' j).1 <;> simpa only [h, if_true, if_false] using hlabel i j) ψ x b
    rw [hvec]
    rfl
