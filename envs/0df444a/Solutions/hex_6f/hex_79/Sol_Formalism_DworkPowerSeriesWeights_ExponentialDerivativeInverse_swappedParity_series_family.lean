-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.ExponentialDerivativeInverse.swappedParity_series_family
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:00:30.814715+00:00
-- url     : https://prove2.me/submissions/1a8c8f36-4ae1-45fb-b457-d6acb695ffea

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_90.hex_6a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HomWProd
import Definitions.hex_3c.hex_a2.Def_Formalism_GaussJetBounds_GaussJetProofs_ExistsNeZeroOfFinsumNeZero
import Theorems.hex_99.hex_86.Thm_Formalism_DworkPowerSeriesWeights_ExponentialDerivativeInverse_inSub_X
import Theorems.hex_fc.hex_b7.Thm_Formalism_DworkPowerSeriesWeights_ExponentialDerivativeInverse_homW_X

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
universe u v w
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.DworkPowerSeriesWeights.ExponentialDerivativeInverse
variable {K : Type u} [NormedField K] {d : ℕ}
variable {K0 : Subfield K} {l : ℕ}
namespace Formalism.DworkPowerSeriesWeights.ExponentialDerivativeInverse
theorem _root_.solution : Fam K0 l (s2 (K := K) (d := d)) := by
  intro s
  unfold s2
  split_ifs
  · exact ⟨by simp, inSub_X _, homW_X (true, s)⟩
  · exact ⟨by simp, inSub_X _, homW_X (false, s)⟩
end Formalism.DworkPowerSeriesWeights.ExponentialDerivativeInverse
