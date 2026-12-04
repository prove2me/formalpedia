-- Prove2me | solution 1 for PositivityTheory.RgJS.LocalizationEmbedding.padS_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:02:51.656671+00:00
-- url     : https://prove2.me/submissions/0b0d55b3-0cbd-4564-bcff-18f52dd0ccca

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy
import Theorems.hex_f5.hex_af.Thm_PositivityTheory_RgJS_LocalizationEmbedding_padN_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalizationEmbedding
namespace PositivityTheory.RgJS.LocalizationEmbedding
theorem _root_.solution {m k : ℕ} (hk : k ≤ m) : Function.Injective (padS hk) := fun l l' h =>
  Subtype.ext (padN_inj hk (congrArg Subtype.val h))
end PositivityTheory.RgJS.LocalizationEmbedding
