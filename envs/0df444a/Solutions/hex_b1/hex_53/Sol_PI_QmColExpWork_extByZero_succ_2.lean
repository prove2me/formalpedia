-- Prove2me | solution 2 for PI.QmColExpWork.extByZero_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:40.2306+00:00
-- url     : https://prove2.me/submissions/9e5210b9-b389-4913-a0d9-db3f93fac8b7

import Definitions.hex_c0.hex_24.Def_Formalism_PeriodIntegrals_QmColExp
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_0a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialFirstColumn_FirstColumnSplitBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PI PI.QmColExpWork
open Formalism.REAL
theorem solution {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin m) : ext0 τ k.succ = (τ k).succ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
