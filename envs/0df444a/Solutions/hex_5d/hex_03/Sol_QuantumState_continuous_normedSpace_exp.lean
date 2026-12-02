-- Prove2me | solution 1 for QuantumState.continuous_normedSpace_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:48.750165+00:00
-- url     : https://prove2.me/submissions/1c11c5e7-fa2b-4bc8-9795-0ecf6d38490f

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv

set_option autoImplicit true
open QuantumState
universe v
variable {ℋ : Type v} [Qudit ℋ]
namespace QuantumState
theorem _root_.solution :
    Continuous (NormedSpace.exp : B ℋ → B ℋ) := by
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : B ℋ),
    ← NormedSpace.expSeries_radius_eq_top ℝ (B ℋ)]
  exact NormedSpace.continuousOn_exp
end QuantumState
