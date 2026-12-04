-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.stTr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T17:51:43.086952+00:00
-- url     : https://prove2.me/submissions/805504c3-795c-4164-83f3-5cf6bf0348f5

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTMul
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomialStatement
import Definitions.hex_97.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSumInnerOfRangeLe
import Definitions.hex_e2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmoothStatement
import Definitions.hex_3a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerIntegralEq
import Theorems.hex_51.hex_87.Thm_GlobalTheory_OpTrace_hasTrace_sum_inner_of_range_le
import Theorems.hex_68.hex_8c.Thm_GlobalTheory_PsCo_Pc3_rangeK
import Theorems.hex_76.hex_9f.Thm_GlobalTheory_PsCo_Pc3_rangeShape
import Theorems.hex_fa.hex_3b.Thm_GlobalTheory_PsCo_Pc3_stTr_of_range_steps
import Theorems.hex_ff.hex_6f.Thm_GlobalTheory_PsCo_Pc3_uFin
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
theorem solution : StTr := by
  exact GlobalTheory.PsCo.Pc3.stTr_of_range_steps GlobalTheory.PsCo.Pc3.uFin GlobalTheory.PsCo.Pc3.rangeShape GlobalTheory.PsCo.Pc3.rangeK GlobalTheory.OpTrace.hasTrace_sum_inner_of_range_le
