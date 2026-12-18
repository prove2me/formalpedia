-- Prove2me | solution 1 for GlobalTheory.Desc.Setup.hasExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:34:10.94091+00:00
-- url     : https://prove2.me/submissions/31f6892e-7252-4255-ac20-30300d1d5d7d

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
import Definitions.hex_76.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDescentSeparatedEmbeddingStatement
import Definitions.hex_ad.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsToSemiAbelianOfLocalGroupsStatement
import Definitions.hex_b9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGroupRangeUnionClosedFibresStatement
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasExtOfSetup
import Theorems.hex_b6.hex_8d.Thm_GlobalTheory_T_abelianSchemeDescentData_charts_common
import Theorems.hex_c5.hex_2a.Thm_GlobalTheory_T_exists_localGroup_range_union_closedFibres
import Theorems.hex_3f.hex_dc.Thm_GlobalTheory_T_extendsToSemiAbelian_of_local_groups
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_T_nonempty_descentSeparatedEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc
namespace GlobalTheory.Desc
namespace Setup
theorem _root_.solution (σ : Setup) : HasExt (awayMap σ.f) σ.A := by
  have hc : σ.Common := GlobalTheory.T.abelianSchemeDescentData_charts_common σ
  obtain ⟨E⟩ := GlobalTheory.T.nonempty_descentSeparatedEmbedding σ hc
  exact GlobalTheory.T.extendsToSemiAbelian_of_local_groups σ E hc (GlobalTheory.T.exists_localGroup_range_union_closedFibres σ E hc)
end Setup
end GlobalTheory.Desc
