-- Prove2me | solution 1 for GlobalTheory.Frames.chartCoverF_of_secBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:49.224685+00:00
-- url     : https://prove2.me/submissions/865eab78-2615-4922-bb55-e93bf3253a70

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TestRingLocalizationAway
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFactorOpenImmersion
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMapStatement
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRingStatement
import Definitions.hex_07.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniversalFrameTestRingStatement
import Definitions.hex_66.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniversalFrameClassifiesFramedPointsStatement
import Definitions.hex_f5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniversalFrameClassifiesUniqueOpenChartStatement
import Definitions.hex_00.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsBorelPairsUniversalFrameOpenChartStatement
import Definitions.hex_96.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChange
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Frames_ChartCover_exists_lift
import Theorems.hex_b3.hex_29.Thm_GlobalTheory_Frames_ChartCover_cls_loc
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_79.hex_43.Thm_GlobalTheory_T_exists_borelPairs_universalFrame_openChart
import Theorems.hex_d3.hex_a1.Thm_GlobalTheory_T_exists_openChart_framedPoint_testRing
import Theorems.hex_39.hex_26.Thm_GlobalTheory_T_exists_universalFrame_testRing
import Theorems.hex_2e.hex_1b.Thm_GlobalTheory_T_universalFrame_classifies_unique_openChart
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.Frames
namespace GlobalTheory.Frames
theorem _root_.solution : Out.SecBaseChangeSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ChartCoverF Xo c := by
  intro hS E _ _ _ H Dw l Xo c S _ _ w w' hw m hm
  obtain ⟨xF, h1, h2⟩ := ChartCover.exists_lift w
  obtain ⟨p, j, y₀, hj, hp⟩ := GlobalTheory.T.exists_openChart_framedPoint_testRing hS E H Dw l Xo c (xF (⟨m, hm.isPrime⟩ : PrimeSpectrum S))
  obtain ⟨A, π, X, s, u, hu⟩ := GlobalTheory.T.exists_universalFrame_testRing hS E H Dw l Xo c p y₀
  obtain ⟨cw, hc, hl⟩ := ChartCover.cls_loc hS hj hu w xF h1 h2 m hp
  obtain ⟨cw', hc', hl'⟩ := ChartCover.cls_loc hS hj hu w' xF (h1.trans hw.symm) h2 m hp
  exact ⟨A, u, cw, cw', GlobalTheory.T.universalFrame_classifies_unique_openChart hS E H Dw l Xo c p.R A.R j y₀ π X s u hj hu,
    GlobalTheory.T.exists_borelPairs_universalFrame_openChart hS E H Dw l Xo c p A j y₀ π X s u hj hu, hc, hl, hc', hl'⟩
end GlobalTheory.Frames
