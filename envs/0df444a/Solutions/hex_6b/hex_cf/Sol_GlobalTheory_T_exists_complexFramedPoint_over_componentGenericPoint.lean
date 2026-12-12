-- Prove2me | solution 1 for GlobalTheory.T.exists_complexFramedPoint_over_componentGenericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:45.395744+00:00
-- url     : https://prove2.me/submissions/2567c756-2364-4b42-a67b-3fa30d4291ae

import Mathlib
import Definitions.hex_c4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexFramedPointOverComponentGenericPoin
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_cb.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexFramedPointOverComponentGenericPoinStatement
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_72.hex_6f.Thm_GlobalTheory_GenCxPt_exists_frPt_ptF_eq_genPt
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Z : Comp Xo c), ∃ y : FrPt Xo c ℂ, ∀ s, ptF y s = genPt Z := by
  first | exact @GlobalTheory.GenCxPt.exists_frPt_ptF_eq_genPt | exact GlobalTheory.GenCxPt.exists_frPt_ptF_eq_genPt | (intros; apply GlobalTheory.GenCxPt.exists_frPt_ptF_eq_genPt <;> assumption)
end _root_.GlobalTheory.T
