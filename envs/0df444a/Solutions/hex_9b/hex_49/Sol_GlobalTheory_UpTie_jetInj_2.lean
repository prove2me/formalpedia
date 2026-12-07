-- Prove2me | solution 2 for GlobalTheory.UpTie.jetInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:18:38.26631+00:00
-- url     : https://prove2.me/submissions/628fe783-17a6-484c-8338-9805b0729a04

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralNormLtTop
import Definitions.hex_4c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_Imports
import Definitions.hex_73.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_JetInj
import Theorems.hex_41.hex_a9.Thm_GlobalTheory_HighOrderVanishing_eq_zero
import Theorems.hex_d7.hex_90.Thm_GlobalTheory_isBigO_of_vanS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UpTie
namespace GlobalTheory.UpTie
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (Xa : ArchInM X) (Fl : FlatM X Xa), JetInj X Xa Fl := by
  intro E _ _ _ r X Xa Fl f hf hV
  have hb : X.IsBddSec (Xa.Fp + Xa.T • Xa.L) f := hf.1
  exact GlobalTheory.HighOrderVanishing.eq_zero E r X Xa Fl f hb
    (GlobalTheory.isBigO_of_vanS E r X Xa Fl _ f hb.1.1 hV)
end GlobalTheory.UpTie
