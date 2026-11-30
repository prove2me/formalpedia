-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__sizeDataAt0_sc_bba15de83408
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:59.526655+00:00
-- url     : https://prove2.me/submissions/ee6a5818-ba22-43f6-89cc-1f71e403d6c8

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_cc.hex_3e.Def_P2M_Def_Formalism_LocalRingCardinality_SpanPowerMembership_SizeData__1ded82bdf0d2e4dc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (D : D7) (hR hTT hEta hT hsb hQS hLw hT2 hmu hDel hv hu0 hu hb he) :
    (sizeDataAt0 D hR hTT hEta hT hsb hQS hLw hT2 hmu hDel hv hu0 hu hb he).sc = sc0 := rfl
end Formalism.BasicNotions.Examples₂
