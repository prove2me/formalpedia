-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_tag_degree_basis
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T12:26:47.647351+00:00
-- url     : https://prove2.me/submissions/441e4975-10c6-4c2b-baf7-faa2af8c4caf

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
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_27.hex_b6.Thm_QuantumLTF_Membership_Supplement_qht_degree_phase_blocks

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Thm49Primitives Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem sequence_hybrid {N : ℕ} (steps : List (Circuit gates12 N))
    (v : EuclideanSpace ℂ (Qubits N)) (path : ℕ → EuclideanSpace ℂ (Qubits N))
    (ε : ℝ) (hstep : ∀ (j : ℕ) (hj : j < steps.length),
      ‖act (steps[j]).unitary (path j) - path (j+1)‖ ≤ ε) :
    ‖act (Circuit.unitary steps.flatten) v - path steps.length‖ ≤
      ‖v - path 0‖ + (steps.length:ℝ)*ε := by
  induction steps generalizing v path with
  | nil => simp [circuit_unitary_nil, act_one]
  | cons G steps ih =>
    rw [List.flatten_cons, circuit_unitary_append, act_mul]
    have htail (j : ℕ) (hj : j < steps.length) :
        ‖act (steps[j]).unitary (path (j+1)) - path ((j+1)+1)‖ ≤ ε := by
      have hj' : j+1 < (G :: steps).length := Nat.succ_lt_succ hj
      have hg : (G :: steps)[j+1]'hj' = steps[j]'hj := by
        first | rfl | exact List.getElem_cons_succ _ _ _
      have H := hstep (j+1) hj'
      change ‖act (Circuit.unitary ((G :: steps)[j+1]'hj')) (path (j+1)) - path ((j+1)+1)‖ ≤ ε at H
      rw [hg] at H
      exact H
    have hfirst : ‖act G.unitary (path 0) - path 1‖ ≤ ε := by
      have hz : 0 < (G :: steps).length := by simp
      have hg : (G :: steps)[0]'hz = G := rfl
      have H := hstep 0 hz
      change ‖act (Circuit.unitary ((G :: steps)[0]'hz)) (path 0) - path 1‖ ≤ ε at H
      rw [hg] at H
      exact H
    have h0 : ‖act G.unitary v - path 1‖ ≤ ‖v-path 0‖ + ε := by
      calc
        _ ≤ ‖act G.unitary v - act G.unitary (path 0)‖ +
            ‖act G.unitary (path 0) - path 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by
          rw [← act_sub, act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup G)]
          exact add_le_add (le_refl _) hfirst
    have H := ih (act G.unitary v) (fun j => path (j+1)) htail
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at *
    exact H.trans (by linarith only [h0])

theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ W : Circuit gates12 (q+(q+a)),
          (W.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ k : Fin D,
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ‖act W.unitary erased - tagged‖ ≤ δ / (2 * Real.sqrt D) := by
  obtain ⟨Cg,Cs,hCg,hCs,h⟩ := qht_degree_phase_blocks
  refine ⟨Cg,Cs,hCg,hCs,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid
  obtain ⟨a₀,ha₀⟩ := h D q hD hDq δ hδ hδ' hlog hgrid
  refine ⟨a₀,?_⟩
  intro a ha
  obtain ⟨before,after,steps,hsize,hlen,hpath⟩ := ha₀ a ha
  let W : Circuit gates12 (q+(q+a)) := before ++ steps.flatten ++ after
  refine ⟨W,hsize,?_⟩
  intro k tagged erased
  obtain ⟨path,hbegin,hend,hstep⟩ := hpath k
  let ε : ℝ := δ/(2*Real.sqrt D*(q+1))
  have hbegin' : act before.unitary erased = path 0 := hbegin
  have hend' : act after.unitary (path steps.length) = tagged := hend
  have hhyb := sequence_hybrid steps (act before.unitary erased) path ε hstep
  rw [hbegin',sub_self,norm_zero,zero_add] at hhyb
  have hact : act W.unitary erased =
      act after.unitary (act (Circuit.unitary steps.flatten)
        (act before.unitary erased)) := by
    dsimp [W]
    rw [circuit_unitary_append, circuit_unitary_append, act_mul, act_mul]
  rw [hact, ← hend', ← act_sub,
    act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup after)]
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hdpos : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  calc
    _ ≤ (steps.length:ℝ)*ε := by simpa only [hbegin'] using hhyb
    _ ≤ ((q:ℝ)+1)*ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show steps.length ≤ q+1 by omega)) he
    _ = _ := by dsimp [ε]; field_simp [ne_of_gt (Real.sqrt_pos.2 hdpos)]
