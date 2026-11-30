-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_rUsp_bot_ce946946fbc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:34.135867+00:00
-- url     : https://prove2.me/submissions/533b4a04-8561-4d11-bd97-b2d17b82b13b

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Theorems.hex_0b.hex_7c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_recordBaseSubspace_top_31106ab2eaee

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {R : Ranks} (D : Rows.Data R)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {μ} (he : D.eOp μ = LinearMap.id) (hi : Function.Injective (D.iota μ)) : D.Usp μ = ⊥ := by
  unfold Rows.Data.Usp; rw [recordBaseSubspace_top D he, LinearMap.ker_eq_bot.mpr hi, inf_bot_eq]
end Formalism.BasicNotions.Examples₂.NZ
