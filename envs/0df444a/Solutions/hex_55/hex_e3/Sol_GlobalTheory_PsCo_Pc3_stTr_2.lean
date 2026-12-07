-- Prove2me | solution 2 for GlobalTheory.PsCo.Pc3.stTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:22:27.411631+00:00
-- url     : https://prove2.me/submissions/8fcedcd3-a68a-413c-985a-4d8daae46906

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTMul
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomialStatement
import Definitions.hex_97.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSumInnerOfRangeLe
import Definitions.hex_e2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmoothStatement
import Definitions.hex_3a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerIntegralEq
import Theorems.hex_fa.hex_3b.Thm_GlobalTheory_PsCo_Pc3_stTr_of_range_steps
import Theorems.hex_51.hex_87.Thm_GlobalTheory_OpTrace_hasTrace_sum_inner_of_range_le
import Theorems.hex_68.hex_8c.Thm_GlobalTheory_PsCo_Pc3_rangeK
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_T_polyCoeff_vectors_lie_in_finiteDimensional_smooth
import Theorems.hex_2a.hex_12.Thm_GlobalTheory_T_shapeIntegratedOperator_ranges_polynomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
namespace GlobalTheory.PsCo.Pc3
theorem _root_.solution : StTr := stTr_of_range_steps GlobalTheory.T.polyCoeff_vectors_lie_in_finiteDimensional_smooth GlobalTheory.T.shapeIntegratedOperator_ranges_polynomial rangeK GlobalTheory.OpTrace.hasTrace_sum_inner_of_range_le
end GlobalTheory.PsCo.Pc3
