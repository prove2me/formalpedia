-- Prove2me | solution 3 for Formalism.InvariantFactorPaths.G7.shiftPoly_expand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:01:41.412482+00:00
-- url     : https://prove2.me/submissions/cf0104fb-4177-451c-a9b6-e3649e32b1f0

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold shiftPoly; try unfold Q.support; try unfold MvPolynomial.C; first | rfl | ring | abel | norm_num | simp_all | grind)
