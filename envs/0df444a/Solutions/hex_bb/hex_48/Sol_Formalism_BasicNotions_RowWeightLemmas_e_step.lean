-- Prove2me | solution 1 for Formalism.BasicNotions.RowWeightLemmas.e_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:53.764053+00:00
-- url     : https://prove2.me/submissions/6ecd5a54-9816-4bfc-abea-86e4ccf7b010

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas
namespace Formalism.BasicNotions.RowWeightLemmas
theorem _root_.solution {R : Ranks} (P : HCParam R) (q : ℕ) (h : q + 1 < R.m) :
    (R.t : ℚ) + 3 ≤ P.e ⟨q + 1, h⟩ - P.e ⟨q, by omega⟩ := by
  have h1 := P.gap_eb ⟨q, by omega⟩ h
  have h2 := P.gap_be ⟨q + 1, h⟩
  linarith
end Formalism.BasicNotions.RowWeightLemmas
