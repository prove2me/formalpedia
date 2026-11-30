-- Prove2me | solution 1 for GlobalTheory.IwaInt.iwasawaInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:07:04.965863+00:00
-- url     : https://prove2.me/submissions/2e38e546-545f-4f6c-98ec-59cd8765c944

import Mathlib
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
import Definitions.hex_05.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompactStatement
import Definitions.hex_27.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaInt
import Theorems.hex_7f.hex_f9.Thm_GlobalTheory_IwaInt_iwasawaInt_of
import Theorems.hex_1a.hex_2a.Thm_GlobalTheory_T_iwasawa_decomp_complexifiedMaxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IwaInt
namespace GlobalTheory.IwaInt
theorem _root_.solution : GlobalTheory.Dec.IwasawaInt := iwasawaInt_of GlobalTheory.T.iwasawa_decomp_complexifiedMaxCompact
end GlobalTheory.IwaInt
