-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.ETerm.mfact_jn
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T09:03:54.660778+00:00
-- url     : https://prove2.me/submissions/ca3b4388-7ac1-4480-bf29-db7265a8243e

import Mathlib
import Definitions.hex_b9.hex_c5.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementE
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_b4.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_NormNatCastLeOfDvd
import Theorems.hex_55.hex_07.Thm_Formalism_InvariantFactorPaths_G7_ETerm_jn_inl
import Theorems.hex_2b.hex_a5.Thm_Formalism_InvariantFactorPaths_G7_ETerm_jn_inr
import Theorems.hex_46.hex_a9.Thm_Formalism_InvariantFactorPaths_G7_ETerm_mfact_eq_prod
import Theorems.hex_27.hex_6a.Thm_Formalism_DworkPowerSeriesWeights_jetPair_C_mul_right
import Theorems.hex_71.hex_17.Thm_Formalism_DworkPowerSeriesWeights_jetPair_eq_sum
import Theorems.hex_61.hex_ee.Thm_Formalism_DworkPowerSeriesWeights_jetPair_sum_right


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
open Formalism.InvariantFactorPaths.G7.ETerm
open Formalism.DworkPowerSeriesWeights (Integral jetPair mfact jetPair_eq_sum jetPair_C_mul_right jetPair_sum_right)
variable {Tp Lw : Type}
namespace Formalism.InvariantFactorPaths.G7.ETerm
theorem _root_.solution [Fintype Tp] [Fintype Lw] (e : Tp →₀ ℕ) (n : Lw →₀ ℕ) :
    mfact (jn e n) = mfact e * mfact n := by
  simp only [mfact_eq_prod, Fintype.prod_sum_type, jn_inl, jn_inr]
end Formalism.InvariantFactorPaths.G7.ETerm
