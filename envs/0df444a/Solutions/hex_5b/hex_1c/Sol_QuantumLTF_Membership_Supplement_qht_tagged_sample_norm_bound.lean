-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_tagged_sample_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T12:14:00.757222+00:00
-- url     : https://prove2.me/submissions/47ef43ee-afaa-4841-b144-0aa887326178

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Theorems.hex_a2.hex_54.Thm_QuantumLTF_Membership_Supplement_qht_scalar_sample_norm_bound

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

private def appendSplit (N a : ℕ) : Qubits (N+a) ≃ Qubits N × Qubits a where
  toFun z := (z ∘ Fin.castAddEmb a, fun j => z (Fin.natAdd N j))
  invFun u := Fin.append u.1 u.2
  left_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv u := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _

private theorem tagged_norm_sq (q a k : ℕ) (u : EuclideanSpace ℂ (Qubits q)) :
    let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
      if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
        u (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
    ‖tagged‖^2 = ‖u‖^2 := by
  classical
  intro tagged
  let z₀ : Qubits a := fun _ => false
  let e := (appendSplit q (q+a)).trans
    (Equiv.prodCongr (Equiv.refl (Qubits q)) (appendSplit q a))
  have entry (r x : Qubits q) (y : Qubits a) :
      ‖tagged (e.symm (r,x,y))‖^2 =
        if r = natToBits q k then (if y = z₀ then ‖u x‖^2 else 0) else 0 := by
    change ‖(if Fin.append r (Fin.append x y) ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, Fin.append r (Fin.append x y) (Fin.natAdd q (Fin.natAdd q j)) = false)
          then u (fun j => Fin.append r (Fin.append x y) (Fin.natAdd q (j.castAdd a))) else 0)‖^2 = _
    have hr : Fin.append r (Fin.append x y) ∘ Fin.castAddEmb (q+a) = r := by
      funext j
      exact Fin.append_left _ _ _
    rw [hr]
    simp only [Fin.append_right, Fin.append_left]
    have hy : (∀ j : Fin a, y j = false) ↔ y = z₀ :=
      ⟨fun h => funext h, fun h j => congrFun h j⟩
    by_cases hr : r = natToBits q k <;> by_cases hy' : y = z₀ <;>
      simp [hr,hy',hy,z₀]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp e.symm (fun i => ‖tagged i‖^2), Fintype.sum_prod_type]
  change (∑ r : Qubits q, ∑ xy : Qubits q × Qubits a, ‖tagged (e.symm (r,xy))‖^2) = _
  simp_rw [Fintype.sum_prod_type, entry]
  rw [Finset.sum_eq_single (natToBits q k)]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

theorem solution :
    ∃ Cg : ℝ, 0 < Cg ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∀ a : ℕ, ∀ k : Fin D,
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            ‖tagged‖^2 ≤ 1 + δ^2/16 := by
  obtain ⟨Cg,hCg,h⟩ := qht_scalar_sample_norm_bound
  refine ⟨Cg,hCg,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid a k tagged
  calc
    ‖tagged‖^2 = ‖discreteHermiteKet q k‖^2 := tagged_norm_sq q a k _
    _ ≤ _ := h D q hD hDq δ hδ hδ' hlog hgrid k
