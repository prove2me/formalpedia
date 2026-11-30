-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.IsRatio.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:45.233706+00:00
-- url     : https://prove2.me/submissions/0962d40d-49ca-424a-846c-2018558a2bd7

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_AmpleSpan_exists_chart_of_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
namespace GlobalTheory.AmpleSpan
namespace IsRatio
theorem _root_.solution {H : LB X} {s t : LB.Sec H} {r r' : Γ(X, nonzeroLocus t)}
    (h : IsRatio s t r) (h' : IsRatio s t r') : r = r' := by
  refine fn_ext fun x hx => ?_
  obtain ⟨k, hk⟩ := exists_chart_of_mem t hx
  exact ((mem_nonzeroLocus_iff_gs t (𝟙 X) x hk).1 hx).mul_right_cancel
    ((h.gs (𝟙 X) x hx hk).symm.trans (h'.gs (𝟙 X) x hx hk))
end IsRatio
end GlobalTheory.AmpleSpan
