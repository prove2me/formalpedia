-- Prove2me | solution 1 for GlobalTheory.Core.Int.Model.valGe_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:17:35.303041+00:00
-- url     : https://prove2.me/submissions/82bf40ae-630c-4a4f-a1a1-c6b8843327f9

import Mathlib
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_47.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AdmissiblePeriodOfPeriodInt
import Theorems.hex_ce.hex_c7.Thm_Formalism_MainNotions_WeightDegreeSizes_pair_add_ge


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
theorem _root_.solution {w : D.what₂.places.Pl} {z z' : ℂ} {s : ℝ} (h : ValGe D w z s) (h' : ValGe D w z' s) :
    ValGe D w (z + z') s := by
  obtain ⟨y, rfl, hv⟩ := h
  obtain ⟨y', rfl, hv'⟩ := h'
  exact ⟨y + y', map_add _ _ _, WeightDegreeSizes.pair_add_ge D w hv hv'⟩
end GlobalTheory.Core.Int.Model
