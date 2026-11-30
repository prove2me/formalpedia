-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_full_78f43c8e6e71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:11.068738+00:00
-- url     : https://prove2.me/submissions/154a017c-c9bc-45e6-abee-5e3ab3c6fe93

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_74.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cechD_cechD_9b15ff5ea35a
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace KHCechDSq
theorem _root_.solution : KH.CechDSqStatement := by
  intro S _ K _ _ ι _ _ M _ _ _ _ n
  exact LinearMap.ext fun φ => KHCechDSq.cechD_cechD S M n φ
end KHCechDSq
end GroundTheory.Heights₂.Heights.Kleiman
