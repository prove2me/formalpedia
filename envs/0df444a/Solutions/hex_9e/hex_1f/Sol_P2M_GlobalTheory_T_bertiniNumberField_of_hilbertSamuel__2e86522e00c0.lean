-- Prove2me | solution 1 for P2M_GlobalTheory_T_bertiniNumberField_of_hilbertSamuel__2e86522e00c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:35:30.808895+00:00
-- url     : https://prove2.me/submissions/2b5c42b7-0ce1-421f-8ff5-386101870d0a

import Mathlib
import Definitions.hex_09.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniNumberFieldOfHilbertSamuel
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_85.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniNumberFieldOfHilbertSamuelQuotedStatement
import Theorems.hex_16.hex_05.Thm_GlobalTheory_HSShort_bertiniNumberField_of_hilbertSamuel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Quoted → BertiniNF := by
  first | exact @GlobalTheory.HSShort.bertiniNumberField_of_hilbertSamuel | exact GlobalTheory.HSShort.bertiniNumberField_of_hilbertSamuel | (intros; apply GlobalTheory.HSShort.bertiniNumberField_of_hilbertSamuel <;> assumption)
end _root_.GlobalTheory.T
