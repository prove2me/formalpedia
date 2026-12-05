-- Prove2me | solution 1 for GlobalTheory.JSW.RapidCoef.continuous_smul_adj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:42:27.17491+00:00
-- url     : https://prove2.me/submissions/c3eff04e-1f56-470b-b19e-35bfe17f6e4a

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_81.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.JSW.RapidCoef
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
theorem solution : Continuous fun q : Cinf E × Lie E a => toL (q.1 • (Matrix.of q.2).adjugate) := by
  change Continuous fun q : Cinf E × Matrix (Fin a) (Fin a) (Cinf E) => q.1 • q.2.adjugate
  fun_prop
