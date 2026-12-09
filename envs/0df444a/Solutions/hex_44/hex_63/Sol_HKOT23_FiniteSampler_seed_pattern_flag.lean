-- Prove2me | solution 1 for HKOT23.FiniteSampler.seed_pattern_flag
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:56:49.569589+00:00
-- url     : https://prove2.me/submissions/e91a4cd0-d31f-4bec-a118-00a0f62cc5fd

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix
open Thm49Primitives Thm410Router

private theorem eqCtrlX_entry (h : ℕ) (pat : Qubits h) (y z : Qubits (h+1)) :
    eqCtrlMat h pat pauliX y z =
      if y = (if z ∘ Fin.castSucc = pat then Function.update z (Fin.last h) (!z (Fin.last h)) else z)
      then 1 else 0 := by
  classical
  have E (w : Qubits (h+1)) :
      y=w ↔ (∀ i : Fin h, y i.castSucc=w i.castSucc) ∧ y (Fin.last h)=w (Fin.last h) := by
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl,rfl⟩
    · rintro ⟨H,F⟩
      funext i
      exact Fin.lastCases F H i
  have P : (∀ i : Fin h, z i.castSucc=pat i) ↔ z ∘ Fin.castSucc=pat :=
    ⟨funext,fun H i => congrFun H i⟩
  have N (i : Fin h) : i.castSucc ≠ Fin.last h := by
    intro hi
    have H := congrArg Fin.val hi
    exact i.isLt.ne (by simpa using H)
  unfold eqCtrlMat
  change (if ∀ i : Fin h, y i.castSucc=z i.castSucc then
      if ∀ i : Fin h, z i.castSucc=pat i then pauliX (y (Fin.last h)) (z (Fin.last h))
      else if y (Fin.last h)=z (Fin.last h) then 1 else 0
    else 0) = _
  by_cases hp : z ∘ Fin.castSucc=pat
  · simp only [if_pos hp,if_pos (P.mpr hp),E,Function.update_of_ne (N _),Function.update_self]
    by_cases H : ∀ i : Fin h, y i.castSucc=z i.castSucc
    · simp only [if_pos H,and_iff_right H]
      cases Hy : y (Fin.last h) <;> cases Hz : z (Fin.last h) <;> simp [pauliX,Hy,Hz]
    · simp [H]
  · simp only [if_neg hp,if_neg (mt P.mp hp),E]
    by_cases H : ∀ i : Fin h, y i.castSucc=z i.castSucc <;> simp [H]

theorem solution (h N : ℕ) (pat : Qubits h) (E : Fin (h+1+h) ↪ Fin N) :
    ∃ C : Circuit gates12 N, C.size ≤ 12*(h+1) ∧
      ∀ z : Qubits N, (∀ a : Fin h, z (E (Fin.natAdd (h+1) a))=false) →
        let seed := fun j : Fin h => z (E (j.castSucc.castAdd h))
        let flag := E ((Fin.last h).castAdd h)
        act C.unitary (ket z) =
          ket (if seed=pat then Function.update z flag (!z flag) else z) := by
  classical
  let L := multiEqCtrl1 h pat pauliX pauliX_mem_unitaryGroup
  refine ⟨(L.mapWires E).toCircuit,?_,?_⟩
  · change (L.mapWires E).size ≤ 12*(h+1)
    rw [LayeredCircuit.mapWires_size]
    exact multiEqCtrl1_size h pat pauliX pauliX_mem_unitaryGroup
  intro z hz seed flag
  let main : Fin (h+1) ↪ Fin N := (Fin.castAddEmb h).trans E
  let x := z ∘ main
  let y := if x ∘ Fin.castSucc=pat then Function.update x (Fin.last h) (!x (Fin.last h)) else x
  have H := act_mapWires_implementsOnClean L (eqCtrlMat h pat pauliX)
    (multiEqCtrl1_implements h pat pauliX pauliX_mem_unitaryGroup) E z hz
  change act (L.mapWires E).unitary (ket z) =
    ∑ w : Qubits (h+1), eqCtrlMat h pat pauliX w x • ket (updateOn main z w) at H
  change act (L.mapWires E).unitary (ket z) = _
  rw [H]
  have Eq (w : Qubits (h+1)) : eqCtrlMat h pat pauliX w x = if w=y then 1 else 0 :=
    eqCtrlX_entry h pat w x
  simp_rw [Eq,ite_smul,one_smul,zero_smul]
  rw [Fintype.sum_ite_eq']
  apply congrArg ket
  have read : x ∘ Fin.castSucc = seed := rfl
  by_cases hh : seed=pat
  · rw [if_pos hh]
    have Y : y = Function.update x (Fin.last h) (!x (Fin.last h)) := if_pos (read.symm ▸ hh)
    rw [Y]
    funext j
    by_cases hj : j ∈ Set.range main
    · obtain ⟨i,rfl⟩ := hj
      rw [updateOn_apply_emb]
      by_cases hi : i=Fin.last h
      · subst i
        have A : main (Fin.last h)=flag := rfl
        simp [A,x,Function.comp_apply]
      · have he : main i ≠ flag := fun h => hi (main.injective h)
        rw [Function.update_of_ne hi,Function.update_of_ne he]
        rfl
    · have he : j ≠ flag := fun he => hj ⟨Fin.last h,he.symm⟩
      rw [updateOn_apply_not_mem _ _ _ hj, Function.update_of_ne he]
  · rw [if_neg hh]
    have Y : y = x := if_neg (read.symm ▸ hh)
    rw [Y]
    funext j
    by_cases hj : j ∈ Set.range main
    · obtain ⟨i,rfl⟩ := hj
      exact updateOn_apply_emb main z x i
    · exact updateOn_apply_not_mem main z x hj
