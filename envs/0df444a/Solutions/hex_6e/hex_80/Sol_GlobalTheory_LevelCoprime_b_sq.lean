-- Prove2me | solution 1 for GlobalTheory.LevelCoprime.b_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:17:57.280862+00:00
-- url     : https://prove2.me/submissions/686187d4-684e-44ad-a44e-d7ab32c691c0

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G NumberField GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
open GlobalTheory GlobalTheory.LevelCoprime
open Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.LevelCoprime
theorem _root_.solution : H.sqrtMinusD ^ 2 = -(H.d : H.E) := H.sqd_sq
end GlobalTheory.LevelCoprime
