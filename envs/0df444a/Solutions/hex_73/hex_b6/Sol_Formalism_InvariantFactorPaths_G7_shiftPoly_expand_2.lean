-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.G7.shiftPoly_expand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:29:48.576774+00:00
-- url     : https://prove2.me/submissions/e2534078-b529-4e80-9309-79178841d233

import Mathlib
import Definitions.hex_e8.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementAB
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_7a.hex_0f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BiHomSum
import Definitions.hex_a3.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegLESum
import Definitions.hex_a9.hex_33.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_FinsuppStepInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (jetPair)
variable {K ι κ : Type} [Field K] [Fintype κ]
theorem solution (b : κ → ι → K) (Q : MvPolynomial ι K) :
    shiftPoly b Q = ∑ d ∈ Q.support, MvPolynomial.C (MvPolynomial.C (MvPolynomial.coeff d Q)) *
      ∏ i ∈ d.support, shiftGen b i ^ d i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
