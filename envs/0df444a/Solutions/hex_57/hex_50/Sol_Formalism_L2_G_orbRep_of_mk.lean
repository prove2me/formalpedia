-- Prove2me | solution 1 for Formalism.L2.G.orbRep_of_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:49:57.985495+00:00
-- url     : https://prove2.me/submissions/5456a99a-4f1b-49a9-b6ed-9ff693521e0e

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
namespace Formalism.L2.G
theorem _root_.solution (v : Fin (nOrb z)) (g : G) (h : (QuotientGroup.mk g : G ⧸ Subgroup.zpowers z) = orbEquiv z v) :
    orbRep z v = OrbSec.sec z g := by
  unfold orbRep
  apply OrbSec.sec_const
  apply QuotientGroup.eq.1
  rw [QuotientGroup.out_eq', h]
end Formalism.L2.G
