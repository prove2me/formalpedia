-- Prove2me | solution 1 for Formalism.MainNotions.G.IsCs.three_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:20:57.999366+00:00
-- url     : https://prove2.me/submissions/83993b5b-00d2-479f-8d40-fae2a0172848

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.G
namespace IsCs
theorem _root_.solution {D : D7} {p : ℕ} (h : IsCs D p) : 3 ≤ addOrderOf (hP D p) := by
  obtain ⟨-, hodd, hne⟩ := h
  have h1 : addOrderOf (hP D p) ≠ 1 := fun h1 => hne (by
    have h2 := addOrderOf_nsmul_eq_zero (hP D p)
    rwa [h1, one_nsmul] at h2)
  obtain ⟨k, hk⟩ := hodd
  omega
end IsCs
end Formalism.MainNotions.G
