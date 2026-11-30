-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.KernelBK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:33:15.958214+00:00
-- url     : https://prove2.me/submissions/792e7080-417e-4e4b-8ffb-4cdf6aa7d6a8

import Mathlib
import Definitions.hex_b9.hex_c5.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementE
import Definitions.hex_b5.hex_e8.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementGK
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Theorems.hex_21.hex_e2.Thm_Formalism_InvariantFactorPaths_G7_EGaussK_descend
import Theorems.hex_5d.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_DeterminantJetScaling_deg_eq
import Theorems.hex_2e.hex_a0.Thm_Formalism_InvariantFactorPaths_G7_DeterminantJetScaling_descend
import Theorems.hex_58.hex_2f.Thm_Formalism_InvariantFactorPaths_G7_DeterminantJetScaling_frameJet_scale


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
open Formalism.DworkPowerSeriesWeights (Integral mvExp frameJet jetPair minorProd)
open Formalism.GrowthSums (gamP rhoP gainG excessGain)
open EGaussK DeterminantJetScaling ScaledSeriesSubstitution
namespace Formalism.InvariantFactorPaths.G7
theorem _root_.solution (h : GaussBK) : KernelBK := by
  intro K _ _ _ p _ ν r0 r1 i _ u ϖ Th TT colN hts hp I h2 hn hi hϖ hu hF n
  have hb := h K p ν r0 r1 i u _ TT colN hts hp I h2 hn hi hu hF n
  rw [deg_eq] at hb
  refine EGaussK.descend hn hϖ _ _ _ _ ?_ hb
  rw [frameJet_scale, MvPolynomial.coeff_C_mul, mul_left_comm]
end Formalism.InvariantFactorPaths.G7
