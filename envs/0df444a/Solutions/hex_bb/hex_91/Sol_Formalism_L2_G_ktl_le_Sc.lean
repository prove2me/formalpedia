-- Prove2me | solution 1 for Formalism.L2.G.ktl_le_Sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:37.744878+00:00
-- url     : https://prove2.me/submissions/745ef8c6-b11f-4de3-886f-336e160365d4

import Definitions.hex_b6.hex_38.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_CloudBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
import Theorems.hex_e9.hex_5d.Thm_Formalism_L2_G_ktl_le_Del
import Theorems.hex_90.hex_e2.Thm_Formalism_L2_G_five_le_k

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.G
namespace Formalism.L2.G
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) : 20 * ((D.R.k : ℝ) + D.R.t + 1) ≤ L.Sc := by
  have h1 := ktl_le_Del P
  have h2 := five_le_k D.R
  have h3 : (0 : ℝ) ≤ (D.R.t : ℝ) := Nat.cast_nonneg _
  rw [L.Sc_eq]
  nlinarith
end Formalism.L2.G
