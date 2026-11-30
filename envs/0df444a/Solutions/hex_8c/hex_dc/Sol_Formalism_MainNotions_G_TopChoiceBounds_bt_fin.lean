-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:05.381397+00:00
-- url     : https://prove2.me/submissions/9e118368-705e-41a7-8937-4e1763eddfd0

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {t c1 C Z : ℝ} (hc : 0 ≤ c1) (h : c1 + 1 ≤ C) (hZ : 1 ≤ Z) (ht : t ≤ c1 * Z) : ((⌈t⌉₊ : ℕ) : ℝ) ≤ C * Z := by
  have h0 : 0 ≤ c1 * Z := mul_nonneg hc (by linarith)
  have h1 : ((⌈t⌉₊ : ℕ) : ℝ) ≤ ((⌈c1 * Z⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.ceil_mono ht
  have h2 := Nat.ceil_lt_add_one h0
  nlinarith
end Formalism.MainNotions.G.TopChoiceBounds
