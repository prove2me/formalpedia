-- Prove2me | solution 1 for HKOT23.BHH.localWordCircuit_unitary
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:09.624287+00:00
-- url     : https://prove2.me/submissions/204dc59a-ec15-4e40-bb8b-1bb7431af8df

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_8d.hex_66.Def_HKOT23Verified_Section5CircuitValidity
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership
open scoped Kronecker



theorem section5_matrix_list_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (l : List (Matrix α α ℂ)) (hl : ∀ U ∈ l, U ∈ Matrix.unitaryGroup α ℂ) :
    l.prod ∈ Matrix.unitaryGroup α ℂ := by
  induction l with
  | nil => exact one_mem _
  | cons U l ih =>
    exact mul_mem (hl U (List.mem_cons_self))
      (ih (fun A hA => hl A (List.mem_cons_of_mem U hA)))

theorem section5_circuit_unitary {S : Set Gate} (hS : ∀ g ∈ S, g.IsUnitary)
    {n : ℕ} (c : Circuit S n) : c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  classical
  apply section5_matrix_list_unitary
  intro U hU
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hU)
  exact section5_embed_unitary g.gate.mat (hS g.gate g.mem) g.wires









end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms QuantumLTF.Membership
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {b : ℕ} (hb : 2 ≤ b) (n : ℕ)
    (edges : Fin n → Fin (b-1)) (gates : Fin n → Matrix.unitaryGroup (Fin 4) ℂ) :
    (HKOT23.BHH.localWordCircuit hb n edges gates).unitary ∈ Matrix.unitaryGroup (Qubits b) ℂ :=
  section5_circuit_unitary (fun _ hg => hg.1) _
