-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.gauss_a_two_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T17:05:51.137575+00:00
-- url     : https://prove2.me/submissions/8658ea7c-744b-4537-bd0b-1c8cdd7c3703

import Mathlib
import Definitions.hex_19.hex_99.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementG
import Definitions.hex_80.hex_12.Def_Formalism_GaussJetBounds_GaussJetProofs_GField
import Definitions.hex_7d.hex_f4.Def_Formalism_GaussJetBounds_GaussJetProofs_FJEval
import Definitions.hex_19.hex_b5.Def_Formalism_GaussJetBounds_GaussJetProofs_Labels
import Definitions.hex_ef.hex_73.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KOneConsequence
import Definitions.hex_24.hex_f9.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGauss
import Theorems.hex_ec.hex_2e.Thm_Formalism_InvariantFactorPaths_G7_gauss_a_two_of_entry
import Theorems.hex_00.hex_a3.Thm_Formalism_InvariantFactorPaths_G7_Top_entry_a_two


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
open Formalism.DworkPowerSeriesWeights (Integral frameJet jetPair minorProd)
open Formalism.GrowthSums (gamP rhoP gainG excessGain)
open EGauss
namespace Formalism.InvariantFactorPaths.G7
theorem _root_.solution : FrameJetCappedBound := gauss_a_two_of_entry Top.entry_a_two
end Formalism.InvariantFactorPaths.G7
