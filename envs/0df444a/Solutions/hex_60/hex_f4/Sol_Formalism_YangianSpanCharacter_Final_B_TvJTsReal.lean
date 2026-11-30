-- Prove2me | solution 1 for Formalism.YangianSpanCharacter.Final.B_TvJTsReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T03:38:08.775967+00:00
-- url     : https://prove2.me/submissions/e9a1537b-cde1-48a1-8f1a-ca9eb14903a7

import Definitions.hex_45.hex_f4.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_TransposeSymplecticShift
import Definitions.hex_16.hex_41.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_RttRelation
import Definitions.hex_9c.hex_e3.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_SymplecticTransposeEntryZeroOne
import Definitions.hex_28.hex_c1.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_DiagonalEntryEqOfModularRelation
import Definitions.hex_43.hex_2b.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_SpanCharacterIdentity
import Definitions.hex_60.hex_1b.Def_Formalism_YangianSpanCharacter_ModHypYangian
import Definitions.hex_5e.hex_25.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_MinusFrameIdentity
import Definitions.hex_87.hex_4a.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_TransposeJReversed
import Definitions.hex_fb.hex_8c.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_TransposeJTransposeReal
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Theorems.hex_7b.hex_a5.Thm_Formalism_YangianSpanCharacter_P_twisted_j_transpose_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.YangianSpanCharacter Formalism.YangianSpanCharacter.Final
namespace Formalism.YangianSpanCharacter.Final
theorem _root_.solution : Formalism.YangianSpanCharacter.B.TvJTsReal := Formalism.YangianSpanCharacter.P.twisted_j_transpose_real
end Formalism.YangianSpanCharacter.Final
