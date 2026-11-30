-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.latInst_nonempty_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:44.183552+00:00
-- url     : https://prove2.me/submissions/f9ffe87f-c94e-4d0b-8ecd-a962730d0013

import Definitions.hex_6c.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLoc
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (D : D7) : Nonempty (LatInst D) ↔ GatHasPlaces D := by
  constructor
  · rintro ⟨Y⟩ u w hg
    exact lt_of_le_of_lt (Nat.zero_le _) (Y.vOf u w hg 0).isLt
  · intro h
    exact ⟨latOf D h⟩
end Formalism.MainNotions.G.Inhab
