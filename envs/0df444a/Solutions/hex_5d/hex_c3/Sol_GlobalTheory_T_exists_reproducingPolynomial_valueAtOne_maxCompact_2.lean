-- Prove2me | solution 2 for GlobalTheory.T.exists_reproducingPolynomial_valueAtOne_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:54.06223+00:00
-- url     : https://prove2.me/submissions/d76afb87-e43b-41a4-8f9e-262d2dd56650

import Mathlib
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_d2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompactStatement
import Theorems.hex_7a.hex_f2.Thm_GlobalTheory_PsCo_Pc3_ReproPf_fock_reproducing_formula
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
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.PsCo.Pc3.Repro := by
  first | exact @GlobalTheory.PsCo.Pc3.fock_reproducing_formula | exact GlobalTheory.PsCo.Pc3.fock_reproducing_formula | (intros; apply GlobalTheory.PsCo.Pc3.fock_reproducing_formula <;> assumption)
end _root_.GlobalTheory.T
