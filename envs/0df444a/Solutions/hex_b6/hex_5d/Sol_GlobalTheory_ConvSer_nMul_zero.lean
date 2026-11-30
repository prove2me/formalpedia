-- Prove2me | solution 1 for GlobalTheory.ConvSer.nMul_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:24.286533+00:00
-- url     : https://prove2.me/submissions/0b869ed1-b893-4674-8c6f-be4a1bd57a67

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer
namespace GlobalTheory.ConvSer
theorem _root_.solution {R : Type*} [CommRing R] (F : FormalGroup R) : nMul F 0 = 0 := rfl
end GlobalTheory.ConvSer
