-- Prove2me | solution 1 for GlobalTheory.T.finiteAlgebraAdelicLattice_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:44.510412+00:00
-- url     : https://prove2.me/submissions/307e6d24-a3e4-47bc-93c6-e82de18f41aa

import Mathlib
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProof
import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_43.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProofStatement
import Theorems.hex_28.hex_08.Thm_GlobalTheory_RegSSLattice_tensorLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RegSS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.RegSS.TensorLattice := by
  first | exact @GlobalTheory.RegSSLattice.tensorLattice | exact GlobalTheory.RegSSLattice.tensorLattice | (intros; apply GlobalTheory.RegSSLattice.tensorLattice <;> assumption)
end _root_.GlobalTheory.T
