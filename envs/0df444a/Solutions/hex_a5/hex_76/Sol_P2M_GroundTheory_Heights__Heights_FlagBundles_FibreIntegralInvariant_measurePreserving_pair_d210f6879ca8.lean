-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurePreserving_pair_d210f6879ca8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:15:30.151131+00:00
-- url     : https://prove2.me/submissions/c4cfa8a5-2325-441c-9d3f-4e55e2b862ed

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
import Theorems.hex_bb.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurePreserving_sphereMap_c62584205ee9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
theorem _root_.solution (R : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (Prod.map (sphereMap R) (sphereMap R)) pairMeasure pairMeasure :=
  (measurePreserving_sphereMap R).prod (measurePreserving_sphereMap R)
end GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
