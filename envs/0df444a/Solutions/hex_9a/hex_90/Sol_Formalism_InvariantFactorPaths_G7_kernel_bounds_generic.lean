-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.kernel_bounds_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:43.976499+00:00
-- url     : https://prove2.me/submissions/cea04bc9-f422-4cdb-b296-b80a3cb07232

import Mathlib
import Definitions.hex_b9.hex_c5.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementE
import Definitions.hex_b5.hex_e8.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementGK
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Theorems.hex_50.hex_fc.Thm_Formalism_InvariantFactorPaths_G7_kernel_a_one_generic
import Theorems.hex_48.hex_e2.Thm_Formalism_InvariantFactorPaths_G7_kernel_a_two_generic
import Theorems.hex_cb.hex_78.Thm_Formalism_InvariantFactorPaths_G7_kernel_b_generic
import Theorems.hex_c2.hex_3b.Thm_Formalism_InvariantFactorPaths_G7_kernel_bounds_generic_of_uniform
import Theorems.hex_89.hex_da.Thm_Formalism_InvariantFactorPaths_G7_theorem_s_uniform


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
theorem _root_.solution : KernelBoundsGeneric := by
  exact kernel_bounds_generic_of_uniform theorem_s_uniform kernel_a_one_generic kernel_a_two_generic kernel_b_generic
end Formalism.InvariantFactorPaths.G7
