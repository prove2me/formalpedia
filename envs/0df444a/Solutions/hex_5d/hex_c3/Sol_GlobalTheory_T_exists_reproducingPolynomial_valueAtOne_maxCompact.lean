-- Prove2me | solution 1 for GlobalTheory.T.exists_reproducingPolynomial_valueAtOne_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T17:08:52.268561+00:00
-- url     : https://prove2.me/submissions/b05c9a18-93d2-4256-a8f3-480c696116c4

import Mathlib
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_d2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompactStatement
import Theorems.hex_86.hex_52.Thm_GlobalTheory_PsCo_Pc3_fock_reproducing_formula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.PsCo.Pc3.Repro := by
  exact GlobalTheory.PsCo.Pc3.fock_reproducing_formula
