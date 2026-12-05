-- Prove2me | solution 1 for GlobalTheory.T.polyCoeff_vectors_lie_in_finiteDimensional_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:17:39.836539+00:00
-- url     : https://prove2.me/submissions/6938da4b-4273-4ccf-bd65-8ee563660b3e

import Mathlib
import Definitions.hex_cd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmooth
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_e2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmoothStatement
import Theorems.hex_ff.hex_6f.Thm_GlobalTheory_PsCo_Pc3_uFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.PsCo.Pc3.UFin := by
  first | exact @GlobalTheory.PsCo.Pc3.uFin | exact GlobalTheory.PsCo.Pc3.uFin | (intros; apply GlobalTheory.PsCo.Pc3.uFin <;> assumption)
