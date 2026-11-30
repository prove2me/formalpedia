-- Prove2me | solution 1 for Formalism.L2.Host.Frame.mem_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:29.529611+00:00
-- url     : https://prove2.me/submissions/9385ed80-80a8-4110-b17b-133ddf34a037

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Theorems.hex_c2.hex_1c.Thm_Formalism_HC_HostRaw_mem_F_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
namespace Formalism.L2.Host.Frame
theorem _root_.solution (x : H.E) : x ∈ H.F ↔ T.j x ∈ H.FQ := H.mem_F_iff T.j x
end Formalism.L2.Host.Frame
