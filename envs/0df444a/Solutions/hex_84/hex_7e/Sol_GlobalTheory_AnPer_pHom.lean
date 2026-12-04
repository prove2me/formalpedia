-- Prove2me | solution 1 for GlobalTheory.AnPer.pHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:06.676991+00:00
-- url     : https://prove2.me/submissions/e3aa33a8-ff7a-47c3-a1ac-387c5d0955a4

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_f9.hex_81.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FamUnif
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsExistAffineZeroSectionStatement
import Definitions.hex_aa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsOfDeRhamClassesUniqueStatement
import Definitions.hex_5f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegrationOverCyclesHom
import Theorems.hex_0d.hex_fd.Thm_GlobalTheory_AnPer_pHom_of
import Theorems.hex_93.hex_98.Thm_GlobalTheory_T_periods_exist_affine_zero_section
import Theorems.hex_8b.hex_1d.Thm_GlobalTheory_T_periods_of_deRham_classes_unique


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
open TopologicalSpace Filter Topology
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CatCoh GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnPer
namespace GlobalTheory.AnPer
theorem _root_.solution : PHom := pHom_of GlobalTheory.T.periods_exist_affine_zero_section GlobalTheory.T.periods_of_deRham_classes_unique
end GlobalTheory.AnPer
