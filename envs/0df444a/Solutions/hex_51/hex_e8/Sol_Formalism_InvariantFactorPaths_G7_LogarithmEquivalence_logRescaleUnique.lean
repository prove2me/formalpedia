-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.logRescaleUnique
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:35:01.937189+00:00
-- url     : https://prove2.me/submissions/59dd812c-7519-4b82-918d-d54d8f8a1ebe

import Mathlib
import Definitions.hex_28.hex_74.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_CyclicPowerClassOfExpEquiv
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_a5.hex_0f.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartB
import Definitions.hex_20.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BallRing
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Theorems.hex_e3.hex_8f.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_right_inv_eq
import Theorems.hex_88.hex_de.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_constantCoeff_lamF
import Theorems.hex_ce.hex_6b.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_coeff_one_lamF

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
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7.LogarithmEquivalence
namespace Formalism.InvariantFactorPaths.G7.LogarithmEquivalence
theorem _root_.solution : LogRescaleUnique := by
  intro K _ p ϖ μ μ' hp _ h0 h0' h h'
  have hc := constantCoeff_lamF p ϖ
  have hu : IsUnit (PowerSeries.coeff 1 (lamF p ϖ)) := by
    rw [coeff_one_lamF hp]
    exact isUnit_one
  have hQ := PowerSeries.subst_substInvOfIsUnit_left (lamF p ϖ) hc hu
  rw [right_inv_eq hc h0 hQ h, right_inv_eq hc h0' hQ h']
end Formalism.InvariantFactorPaths.G7.LogarithmEquivalence
