-- Prove2me | solution 1 for GlobalTheory.T.finrank_frobenius_kernel_hopf_le_pow_cotangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:33:58.751304+00:00
-- url     : https://prove2.me/submissions/4b38bd97-cd5f-45db-b7ba-deca1958c60b

import Mathlib
import Definitions.hex_69.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusKernelHopfLePowCotangent
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusKernelHopfLePowCotangentStatement
import Theorems.hex_ee.hex_36.Thm_GlobalTheory_PDiv_FrobKerOrder_finrank_le_pow_finrank_cot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H] [HopfAlgebra K H] [Module.Finite K H], Module.finrank K (H ⧸ frobKerIdeal p K H) ≤ p ^ Module.finrank K (Cot K H) := by
  first | exact @GlobalTheory.PDiv.FrobKerOrder.finrank_le_pow_finrank_cot | exact GlobalTheory.PDiv.FrobKerOrder.finrank_le_pow_finrank_cot | (intros; apply GlobalTheory.PDiv.FrobKerOrder.finrank_le_pow_finrank_cot <;> assumption)
end _root_.GlobalTheory.T
