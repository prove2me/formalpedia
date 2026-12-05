-- Prove2me | solution 1 for GlobalTheory.ThetaTransform.continuous_finEmbSnd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:15:58.617373+00:00
-- url     : https://prove2.me/submissions/34274cb7-3ef8-4cb4-bdfe-65ecd2cbaf4c

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasisStatement
import Definitions.hex_78.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseThetaTransformHasLevelCompactFiniteSuppor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
open GlobalTheory GlobalTheory.ThetaTransform
theorem solution (F : Type) [Field F] [NumberField F] (N : ℕ) : Continuous (finEmbSnd F N) := by
  exact continuous_const.prodMk (continuous_pi fun i => continuous_const.prodMk (continuous_apply i))
