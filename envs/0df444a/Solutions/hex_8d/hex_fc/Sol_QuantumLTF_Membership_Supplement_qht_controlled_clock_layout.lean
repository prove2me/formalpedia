-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_controlled_clock_layout
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T21:20:56.354231+00:00
-- url     : https://prove2.me/submissions/23360575-ebd5-41a2-9d96-7fcbf3657ea6

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem map_unitary {n m : ℕ} (e : Fin n ↪ Fin m) (f : Circuit gates12 n) :
    Circuit.unitary (f.map (Thm49Primitives.GateApp.mapWires e)) = embedOp f.unitary e := by
  induction f with
  | nil => simp [Circuit.unitary,embedOp_one]
  | cons g f ih =>
    simp only [List.map_cons,circuit_unitary_cons]
    rw [ih,embedOp_mul,embedOp_embedOp]
    rfl

private def place (q n : ℕ) (j : Fin n) : Fin (q+1) ↪ Fin (q+n) where
  toFun := Fin.snoc (α := fun _ => Fin (q+n)) (Fin.castAddEmb n) (Fin.natAdd q j)
  inj' := by
    intro x y he
    revert he
    refine Fin.lastCases ?_ (fun x => ?_) x
    · refine Fin.lastCases (fun _ => rfl) (fun y he => ?_) y
      simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.castAddEmb_apply] at he
      have hh := congrArg Fin.val he
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
      omega
    · refine Fin.lastCases (fun he => ?_) (fun y he => ?_) y
      · simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.castAddEmb_apply] at he
        have hh := congrArg Fin.val he
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
        omega
      · simp only [Fin.snoc_castSucc] at he
        exact congrArg Fin.castSucc ((Fin.castAddEmb n).injective he)

theorem solution (q n : ℕ) (j : Fin n)
    (C : Circuit gates12 (q+1)) (A : Matrix (Qubits q) (Qubits q) ℂ)
    (hC : ∀ x y : Qubits q, ∀ b b' : Bool,
      C.unitary (Fin.snoc (α := fun _ => Bool) x b) (Fin.snoc (α := fun _ => Bool) y b') =
        if b = b' then if b then A x y else (1 : Matrix (Qubits q) (Qubits q) ℂ) x y else 0) :
    ∃ B : Circuit gates12 (q+n), B.size = C.size ∧
      ∀ x y : Qubits q, ∀ u v : Qubits n,
        B.unitary (Fin.append x u) (Fin.append y v) =
          if u = v then if u j then A x y else (1 : Matrix (Qubits q) (Qubits q) ℂ) x y else 0 := by
  classical
  let e := place q n j
  refine ⟨C.map (Thm49Primitives.GateApp.mapWires e),by simp [Circuit.size],?_⟩
  intro x y u v
  rw [map_unitary]
  have hform (x : Qubits q) (u : Qubits n) :
      Fin.append x u ∘ e = Fin.snoc (α := fun _ => Bool) x (u j) := by
    funext p
    refine Fin.lastCases ?_ (fun i => ?_) p
    · simp [e,place,Fin.append_right]
    · simp [e,place,Function.comp_def,Fin.append_left]
  have hout : (∀ k ∉ Set.range e, Fin.append x u k = Fin.append y v k) ↔
      ∀ i : Fin n, i ≠ j → u i = v i := by
    have hr (i : Fin n) : Fin.natAdd q i ∈ Set.range e ↔ i = j := by
      constructor
      · rintro ⟨k,hk⟩
        revert hk
        refine Fin.lastCases (fun hk => ?_) (fun l hk => ?_) k
        · have hv := congrArg Fin.val hk
          simp [e,place] at hv
          exact Fin.ext (by omega)
        · have hv := congrArg Fin.val hk
          simp [e,place] at hv
          omega
      · rintro rfl
        exact ⟨Fin.last q,by simp [e,place]⟩
    constructor
    · intro H i hi
      simpa only [Fin.append_right] using H (Fin.natAdd q i) (fun h => hi ((hr i).1 h))
    · intro H k hk
      revert hk
      refine Fin.addCases (fun i hk => ?_) (fun i hk => ?_) k
      · exact (hk ⟨Fin.castSucc i,by simp [e,place]⟩).elim
      · simpa only [Fin.append_right] using H i (fun hi => hk ((hr i).2 hi))
  simp only [embedOp,Matrix.of_apply,hout,hform,hC]
  by_cases h : u = v
  · subst v
    simp
  · by_cases hj : u j = v j
    · have hrest : ¬ ∀ i : Fin n, i ≠ j → u i = v i := by
        intro H
        apply h
        funext i
        by_cases hi : i = j
        · simpa [hi] using hj
        · exact H i hi
      simp [h,hrest]
    · simp [h,hj]
