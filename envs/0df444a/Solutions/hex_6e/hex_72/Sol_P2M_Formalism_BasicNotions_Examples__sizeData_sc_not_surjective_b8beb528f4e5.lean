-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__sizeData_sc_not_surjective_b8beb528f4e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:02.509297+00:00
-- url     : https://prove2.me/submissions/bd438a93-a1cd-48bb-8156-9f2000003107

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_cc.hex_3e.Def_P2M_Def_Formalism_LocalRingCardinality_SpanPowerMembership_SizeData__1ded82bdf0d2e4dc
import Theorems.hex_59.hex_30.Thm_P2M_Formalism_BasicNotions_Examples__scBig_floor_3ec2340e079b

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
theorem _root_.solution : ∀ D : D7, ¬ ∀ sc : Scale, ∃ L : SizeData₂ D, L.sc = sc := by
  intro D h
  obtain ⟨L, hL⟩ := h (scBig D.host.splitBound)
  have h1 := L.split_tie
  rw [hL, scBig_floor] at h1
  omega
end Formalism.BasicNotions.Examples₂
