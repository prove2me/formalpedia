-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.entZero_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:04:41.744032+00:00
-- url     : https://prove2.me/submissions/b436649f-d7ee-4968-8f42-2fd4709f665c

import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Definitions.hex_02.hex_7b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraEnt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (Dx : DivX D) (Tw : TwForms D) (PE : PlEmb D) [∀ u μ i, IsEmpty ((D.chTw u μ).Y i)]
    [∀ u μ j, IsEmpty ((D.chTw u μ).cls (j + 1))] (w) : (entZero D Dx Tw PE).lam w = PE.lam w := rfl
end Formalism.MainNotions.Inhab
