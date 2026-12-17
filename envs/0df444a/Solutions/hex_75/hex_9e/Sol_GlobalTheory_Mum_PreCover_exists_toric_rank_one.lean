-- Prove2me | solution 1 for GlobalTheory.Mum.PreCover.exists_toric_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:24.307049+00:00
-- url     : https://prove2.me/submissions/66e8df6d-a76f-4c74-a515-b0639f7ec69f

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_3d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricRankOne
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_8f.hex_2c.Thm_GlobalTheory_Mum_LabCover_exists_toric_rank_one
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
attribute [instance] PreCover.grp PreCover.comm
namespace GlobalTheory.Mum
namespace PreCover
theorem _root_.solution : ∃ D : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)),
    Module.finrank ℤ D.toPre.X = 1 ∧ Has D ∧ ∃ C : PreCover D, C.n = 3 := by
  obtain ⟨D, h1, h2, -, C, hC⟩ := LabCover.exists_toric_rank_one
  exact ⟨D, h1, h2, C.toPreCover, hC⟩
end PreCover
end GlobalTheory.Mum
