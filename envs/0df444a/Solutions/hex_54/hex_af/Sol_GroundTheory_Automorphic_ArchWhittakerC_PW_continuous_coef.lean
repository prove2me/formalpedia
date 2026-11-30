-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.PW.continuous_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:32:21.292907+00:00
-- url     : https://prove2.me/submissions/0f18d17e-3f37-4d41-9e01-5d4164db2ef7

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}
namespace GroundTheory.Automorphic.ArchWhittakerC.PW
theorem _root_.solution (N m d : ℕ) : Continuous (coef N m d) := by
  unfold coef
  exact continuous_finset_sum _ fun ij _ => continuous_const.mul (continuous_mono _ _ _ _)
end GroundTheory.Automorphic.ArchWhittakerC.PW
