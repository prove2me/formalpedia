-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.prepare_one_flag
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:19:59.535109+00:00
-- url     : https://prove2.me/submissions/95163d50-d1a7-4a40-9b18-6cb7477b182e

import Mathlib
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Thm49Primitives

theorem solution {m : ℕ} (i : Fin m) :
    ∃ C : Circuit gatesRev m, C.size = 1 ∧
      ∀ z : Qubits m, act C.unitary (ket z) = ket (Function.update z i (!z i)) := by
  let C : Circuit gatesRev m := [section5_rev_not (wire1Emb i)]
  refine ⟨C,rfl,?_⟩
  intro z
  have E : C.unitary = (pauliXGate i).unitary := by rfl
  rw [E,act_pauliXGate_ket]
