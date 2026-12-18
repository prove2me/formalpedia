-- Prove2me | solution 1 for GlobalTheory.ArithmeticHeightTower.Read1.bridge3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:21:39.741237+00:00
-- url     : https://prove2.me/submissions/97f10f01-3d25-4762-b338-7732b746c6dc

import Mathlib
import Definitions.hex_36.hex_93.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_ExistsMetricExtB
import Definitions.hex_ed.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_HeightsOfFormMix
import Theorems.hex_2a.hex_df.Thm_GlobalTheory_ArithmeticHeightTower_Read1_heights_of_form_mix
import Theorems.hex_66.hex_64.Thm_GlobalTheory_ArithmeticHeightTower_Read1_form
import Theorems.hex_f6.hex_64.Thm_GlobalTheory_ArithmeticHeightTower_Read1_mix
import Theorems.hex_c9.hex_4e.Thm_GlobalTheory_ArithmeticHeightTower_Read1_proj
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form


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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Set MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.ArithmeticHeightTower GlobalTheory.ArithmeticHeightTower.Read1
open GlobalTheory.Amb GlobalTheory.Published GlobalTheory.Published.Amb
namespace GlobalTheory.ArithmeticHeightTower.Read1
theorem _root_.solution (HF : FormZ) (HM : MixZ) (HP : ProjQ) : ArFormExists ∧ ArMix ∧ HeightProjection :=
  ⟨form HF, mix HM, proj (heights_of_form_mix HF HM).1 (heights_of_form_mix HF HM).2 HP⟩
end GlobalTheory.ArithmeticHeightTower.Read1
