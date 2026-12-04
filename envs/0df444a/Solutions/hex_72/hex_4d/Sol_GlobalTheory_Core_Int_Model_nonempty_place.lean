-- Prove2me | solution 1 for GlobalTheory.Core.Int.Model.nonempty_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:12:42.01446+00:00
-- url     : https://prove2.me/submissions/4aff05bb-04fe-4859-8c09-e27351cab5f9

import Mathlib
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_47.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AdmissiblePeriodOfPeriodInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Int GlobalTheory.Core.Int.Model
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable (D : D7) (u : D.what₂.Word)
variable {D}
namespace GlobalTheory.Core.Int.Model
theorem _root_.solution : Nonempty D.what₂.places.Pl := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 D.what₂.LL)
  exact ⟨D.plEq.symm ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩⟩
end GlobalTheory.Core.Int.Model
