-- Prove2me | solution 1 for GroundTheory.Global.mixedToInfinite_homeomorphMixedSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:30.328612+00:00
-- url     : https://prove2.me/submissions/d22b1167-4de5-4adf-bc77-e1ee9064c4f1

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_homeomorphMixedSpace_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (x : InfiniteAdeleRing K) :
    mixedToInfinite K (homeomorphMixedSpace K x) = x := by
  rw [homeomorphMixedSpace_apply]
  exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_apply x
end GroundTheory.Global
