-- Prove2me | solution 1 for GlobalTheory.T.multiplicity_at_fitted_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:47:47.952059+00:00
-- url     : https://prove2.me/submissions/f3ed7032-ad4f-41c8-9a74-127aaa303287

import Mathlib
import Definitions.hex_bc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityAtFittedPoints
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityAtFittedPointsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_8e.hex_87.Thm_GlobalTheory_BigTop_Fun_LeafMMTie_mm_tie
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.BigTop.Fun.SetAt → GlobalTheory.BigTop.Fun.MM @GlobalTheory.BigTop.Fun.Comparison₂ := by
  first | exact @GlobalTheory.BigTop.Fun.LeafMMTie.mm_tie | exact GlobalTheory.BigTop.Fun.LeafMMTie.mm_tie | (intros; apply GlobalTheory.BigTop.Fun.LeafMMTie.mm_tie <;> assumption)
end _root_.GlobalTheory.T
