-- Prove2me | solution 1 for VonNeumann.vonNeumannEntropy_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:36.858719+00:00
-- url     : https://prove2.me/submissions/e6768dce-dafe-4aba-baf8-409e1a73d89c

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
import Theorems.hex_54.hex_32.Thm_CFCTransport_cfc_log_toCLM


set_option autoImplicit true
open VonNeumann
open QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]
attribute [local instance 2000]
  instCStarAlgebraContinuousLinearMapComplexIdOfCompleteSpace
namespace VonNeumann
theorem _root_.solution (ρ : L ℋ) :
    vonNeumannEntropy ρ = -(Tr ((ρ.toContinuousLinearMap *
      CFC.log ρ.toContinuousLinearMap : B ℋ) : L ℋ)).re :=
  by
    rw [vonNeumannEntropy, ← CFCTransport.cfc_log_toCLM ρ]
    rfl
end VonNeumann
