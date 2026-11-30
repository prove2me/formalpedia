-- Prove2me | solution 1 for Formalism.L2.G.orbOf_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:56.373672+00:00
-- url     : https://prove2.me/submissions/2259f9b9-8ce2-4937-9379-4ef2eb8a2883

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
namespace Formalism.L2.G
theorem _root_.solution (g : G) (i : ℕ) : orbOf z (g * z ^ i) = orbOf z g := by
  unfold orbOf
  congr 1
  rw [QuotientGroup.eq]
  have : (g * z ^ i)⁻¹ * g = (z ^ i)⁻¹ := by group
  rw [this]
  exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers z i)
end Formalism.L2.G
