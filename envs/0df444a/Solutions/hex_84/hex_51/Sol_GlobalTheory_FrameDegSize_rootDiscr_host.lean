-- Prove2me | solution 1 for GlobalTheory.FrameDegSize.rootDiscr_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:53:33.863436+00:00
-- url     : https://prove2.me/submissions/518b088c-4edd-4adc-88e0-e797e438869b

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.FrameDegSize
namespace GlobalTheory.FrameDegSize
theorem _root_.solution (D : Formalism.BasicNotions.D7) : rootDiscr D.host.E = D.host.rdE := by
  unfold rootDiscr Formalism.BasicNotions.Host.rdE
  rw [Int.cast_abs, one_div]
end GlobalTheory.FrameDegSize
