-- Prove2me | solution 1 for GlobalTheory.Amb.isSeparated_pr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:14.97042+00:00
-- url     : https://prove2.me/submissions/a9285240-3e4b-4ca2-9626-4ed6a5a4003c

import Mathlib
import Definitions.hex_ca.hex_2d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExistsTwistMap
import Definitions.hex_be.hex_b4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
import Definitions.hex_1d.hex_23.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExtLBAmb
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_7e.hex_b2.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_toSpecBase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.Amb
namespace GlobalTheory.Amb
theorem _root_.solution (k : Type) [CommRing k] (m : ℕ) (n : Fin (m + 1) → ℕ) :
    IsSeparated (pr k m n 0) := by
  have hs : IsSeparated (pr k m n 0 ≫ toSpecBase k (n 0)) := by
    rw [pr_toSpecBase]
    infer_instance
  exact IsSeparated.of_comp _ (toSpecBase k (n 0))
end GlobalTheory.Amb
