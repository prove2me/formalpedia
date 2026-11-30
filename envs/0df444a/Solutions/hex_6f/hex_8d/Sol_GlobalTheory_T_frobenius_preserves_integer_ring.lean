-- Prove2me | solution 1 for GlobalTheory.T.frobenius_preserves_integer_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:51:00.921559+00:00
-- url     : https://prove2.me/submissions/2ff72f54-dce5-4f79-bd93-bdbae270bbbd

import Mathlib
import Definitions.hex_0b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPreservesIntegerRing
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ea.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPreservesIntegerRingStatement
import Theorems.hex_02.hex_94.Thm_GlobalTheory_LKLoc_frobR_mem_intR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ), ∀ x ∈ intR p K r, frobR p K r x ∈ intR p K r := by
  first | exact @GlobalTheory.LKLoc.frobR_mem_intR | exact GlobalTheory.LKLoc.frobR_mem_intR | (intros; apply GlobalTheory.LKLoc.frobR_mem_intR <;> assumption)
end _root_.GlobalTheory.T
