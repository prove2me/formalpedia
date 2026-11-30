-- Prove2me | solution 1 for Formalism.NG.blockChiCFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T13:03:28.916975+00:00
-- url     : https://prove2.me/submissions/1a1ad7bc-d821-4c1b-bbab-26b10831816f

import Definitions.hex_02.hex_92.Def_Formalism_CharacterColumnKernels_CharacterColumnKernelEqualityForm
import Definitions.hex_76.hex_20.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_BlockRhoFull
import Definitions.hex_54.hex_b9.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerSmulLe
import Definitions.hex_e9.hex_2d.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_BlockChiOneTriv
import Definitions.hex_15.hex_39.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_ColKerChiOne
import Definitions.hex_5e.hex_1e.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_BlockChiOneFullOf
import Theorems.hex_3a.hex_28.Thm_Formalism_NG_blockChiCFull_of
import Theorems.hex_62.hex_a5.Thm_Formalism_NG_colKerChiC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.NG
universe u₁ u₂ u₃ u₄ u₅ u₆
namespace Formalism.NG
theorem _root_.solution : StatBlockChiCFull := blockChiCFull_of colKerChiC
end Formalism.NG
