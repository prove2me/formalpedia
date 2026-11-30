-- Prove2me | solution 1 for GlobalTheory.Published.SiegelModel.isBC_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:31:39.495456+00:00
-- url     : https://prove2.me/submissions/1a803cf8-18e5-4491-bc34-a7d2dbec59b7

import Mathlib
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelModel
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
omit [NumberField K]
namespace GlobalTheory.Published.SiegelModel
theorem _root_.solution (h : HermFam K (Fin m → K)) : IsBC h h := by
  intro σ i j
  congr 1
end GlobalTheory.Published.SiegelModel
