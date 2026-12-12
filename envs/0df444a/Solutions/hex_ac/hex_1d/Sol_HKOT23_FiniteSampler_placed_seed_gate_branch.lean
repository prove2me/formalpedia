-- Prove2me | solution 1 for HKOT23.FiniteSampler.placed_seed_gate_branch
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:26:06.315024+00:00
-- url     : https://prove2.me/submissions/ca7d9b63-e9ad-4b9f-a746-a93de6fde94a

import Mathlib
import Theorems.hex_4b.hex_53.Thm_HKOT23_FiniteSampler_seed_gate_placement
import Theorems.hex_61.hex_ce.Thm_HKOT23_FiniteSampler_seed_selected_local_gate
import Theorems.hex_e6.hex_5a.Thm_HKOT23_FiniteSampler_embedded_gate_ket_action

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open Matrix QAlgorithms QuantumLTF.Membership
open Thm49Primitives Thm410Router HKOT23.FiniteSampler

open Classical in
theorem solution {h q s b K : ℕ} (loc : Fin h ↪ Fin s) (target : Fin q ↪ Fin b)
    (pat : Qubits h) (A : Matrix (Qubits q) (Qubits q) ℂ)
    (G : Circuit gates12 (q+1)) (hSize : G.size ≤ K)
    (hG : ∀ x y, G.unitary x y =
      if x (Fin.last q) = y (Fin.last q) then
        if x (Fin.last q) then A (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
        else (1 : Matrix (Qubits q) (Qubits q) ℂ) (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      else 0) :
    ∃ C : Circuit gates12 (s+b+(h+1)), C.size ≤ K+24*(h+1) ∧
      ∀ (r r' : Qubits s) (x y : Qubits b) (a : Qubits (h+1)),
        C.unitary (Fin.append (Fin.append r' y) a) (Fin.append (Fin.append r x) (fun _ => false)) =
          if r'=r ∧ a=(fun _ => false) then (if r ∘ loc=pat then embedOp A target else 1) y x else 0 := by
  classical
  let N := s+b+(h+1)
  obtain ⟨E,f,hF,hE,hSeed,hAnc,hData,hDisj⟩ := seed_gate_placement h s q b loc target
  have flag : f (Fin.last q) = E ((Fin.last h).castAdd h) := hF.trans hE.symm
  obtain ⟨C,hC,hAct⟩ := seed_selected_local_gate pat E f flag hDisj A G hSize hG
  refine ⟨C,hC,?_⟩
  intro r r' x y a
  let z : Qubits N := Fin.append (Fin.append r x) (fun _ => false)
  let w : Qubits N := Fin.append (Fin.append r' y) a
  let reg : Fin b ↪ Fin N := (Fin.natAddEmb s).trans (Fin.castAddEmb (h+1))
  let t : Fin q ↪ Fin N := ⟨fun i => f i.castSucc,fun _ _ H => Fin.castSucc_injective _ (f.injective H)⟩
  have htarget : t = target.trans reg := by
    apply Function.Embedding.ext
    intro i
    exact hData i
  have hM : z ∘ reg = x := by
    funext j
    change Fin.append (Fin.append r x) (fun _ => false) ((Fin.natAdd s j).castAdd (h+1)) = _
    rw [Fin.append_left,Fin.append_right]
  have hN : w ∘ reg = y := by
    funext j
    change Fin.append (Fin.append r' y) a ((Fin.natAdd s j).castAdd (h+1)) = _
    rw [Fin.append_left,Fin.append_right]
  have hSeedRead : (fun j => z (E (j.castSucc.castAdd h))) = r ∘ loc := by
    funext j
    rw [hSeed]
    change Fin.append (Fin.append r x) (fun _ => false) (((loc j).castAdd b).castAdd (h+1)) = _
    rw [Fin.append_left,Fin.append_left]
    rfl
  have blank (j : Fin h) : z (E (Fin.natAdd (h+1) j))=false := by
    rw [hAnc]
    exact Fin.append_right _ _ _
  have blankFlag : z (f (Fin.last q))=false := by
    rw [hF]
    exact Fin.append_right _ _ _
  let M : Matrix (Qubits q) (Qubits q) ℂ := if r ∘ loc=pat then A else 1
  have H := hAct z blank blankFlag
  change act C.unitary (ket z) = ∑ u, (if (fun j => z (E (j.castSucc.castAdd h)))=pat then
    A u (z ∘ t) else (1 : Matrix (Qubits q) (Qubits q) ℂ) u (z ∘ t)) • ket (updateOn t z u) at H
  rw [hSeedRead] at H
  have hAct' : act C.unitary (ket z) = act (embedOp (embedOp M target) reg) (ket z) := by
    rw [embedOp_embedOp,← htarget,embedded_gate_ket_action,H]
    by_cases H : r ∘ loc=pat <;> simp only [H,M,if_true,if_false]
  have hEntry : C.unitary w z = embedOp (embedOp M target) reg w z := by
    have H := congrFun (congrArg WithLp.ofLp hAct') w
    simpa [act,ket,PiLp.single_apply,Matrix.mulVec,dotProduct,Fintype.sum_ite_eq'] using H
  change C.unitary w z = _
  rw [hEntry]
  change (if ∀ i, i ∉ Set.range reg → w i=z i then embedOp M target (w ∘ reg) (z ∘ reg) else 0) = _
  rw [hM,hN]
  have hR : (∀ i, i ∉ Set.range reg → w i=z i) ↔ r'=r ∧ a=(fun _ => false) := by
    have hLower (i : Fin s) : ((i.castAdd b).castAdd (h+1) : Fin N) ∉ Set.range reg := by
      rintro ⟨j,H⟩
      have E := congrArg Fin.val H
      change s+j.val=i.val at E
      have := i.isLt
      omega
    have hUpper (i : Fin (h+1)) : (Fin.natAdd (s+b) i : Fin N) ∉ Set.range reg := by
      rintro ⟨j,H⟩
      have E := congrArg Fin.val H
      change s+j.val=s+b+i.val at E
      have := j.isLt
      omega
    constructor
    · intro H
      constructor
      · funext i
        have E := H _ (hLower i)
        change Fin.append (Fin.append r' y) a ((i.castAdd b).castAdd (h+1)) =
          Fin.append (Fin.append r x) (fun _ => false) ((i.castAdd b).castAdd (h+1)) at E
        simp only [Fin.append_left] at E
        exact E
      · funext i
        have E := H _ (hUpper i)
        change Fin.append (Fin.append r' y) a (Fin.natAdd (s+b) i) =
          Fin.append (Fin.append r x) (fun _ => false) (Fin.natAdd (s+b) i) at E
        simpa only [Fin.append_right] using E
    · rintro ⟨hr,ha⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · intro _
          change Fin.append (Fin.append r' y) a ((j.castAdd b).castAdd (h+1)) =
            Fin.append (Fin.append r x) (fun _ => false) ((j.castAdd b).castAdd (h+1))
          rw [hr]
          simp only [Fin.append_left]
        · intro hj
          exact (hj ⟨j,rfl⟩).elim
      · intro _
        change Fin.append (Fin.append r' y) a (Fin.natAdd (s+b) j) =
          Fin.append (Fin.append r x) (fun _ => false) (Fin.natAdd (s+b) j)
        simp only [Fin.append_right,ha]
  have E : embedOp M target = if r ∘ loc=pat then embedOp A target else 1 := by
    by_cases H : r ∘ loc=pat
    · simp [M,H]
    · simp [M,H,embedOp_one]
  rw [E]
  simp only [hR]
