-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitConvTw.emb_snd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T20:58:59.760691+00:00
-- url     : https://prove2.me/submissions/35d415f5-e18a-46fb-b7bd-86c4acbd5ba6

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_75.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevel
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_0d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistBijective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitConvTw
variable {H : Type} [Group H]
theorem solution (σ : H →* H) (d g : H) : (emb σ d g).2 = (σ d)⁻¹ * σ g * σ d := rfl

