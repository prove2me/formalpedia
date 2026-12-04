-- Prove2me | solution 1 for GlobalTheory.Core.Int.Model.perIntOn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:06:45.039675+00:00
-- url     : https://prove2.me/submissions/d3999ebc-3c38-4685-9343-b5a116f51ae8

import Mathlib
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_47.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AdmissiblePeriodOfPeriodInt
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_Core_Int_Model_int_of_valGe
import Theorems.hex_ad.hex_01.Thm_GlobalTheory_Core_Int_Model_valGe_of_int
import Theorems.hex_72.hex_4d.Thm_GlobalTheory_Core_Int_Model_nonempty_place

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
theorem _root_.solution (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) : PerIntOn D u N ↔ ∀ w, PerGeOn D u N w 0 := by
  obtain ⟨w0⟩ := nonempty_place (D := D)
  constructor
  · intro h w φ hφ F hF
    obtain ⟨y, hy⟩ := h φ hφ F hF
    exact hy ▸ valGe_of_int w y
  · intro h φ hφ F hF
    exact int_of_valGe (fun w => h w φ hφ F hF) w0
end GlobalTheory.Core.Int.Model
