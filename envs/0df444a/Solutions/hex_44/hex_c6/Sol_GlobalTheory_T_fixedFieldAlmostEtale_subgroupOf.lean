-- Prove2me | solution 1 for GlobalTheory.T.fixedFieldAlmostEtale_subgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:25:16.046283+00:00
-- url     : https://prove2.me/submissions/3cfebd73-1914-4cc0-bc09-296937adb07d

import Mathlib
import Definitions.hex_b0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleSubgroupOf
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_2b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleSubgroupOfStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L] (U H : Subgroup G), AlmostSep v U → AlmostSep v (U.subgroupOf H) := by
  first | exact @GlobalTheory.AlmostEt.almostSep_subgroupOf | exact GlobalTheory.AlmostEt.almostSep_subgroupOf | (intros; apply GlobalTheory.AlmostEt.almostSep_subgroupOf <;> assumption)
end _root_.GlobalTheory.T
