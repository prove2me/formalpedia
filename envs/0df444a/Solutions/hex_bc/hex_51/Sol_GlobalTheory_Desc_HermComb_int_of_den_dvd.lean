-- Prove2me | solution 1 for GlobalTheory.Desc.HermComb.int_of_den_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:00.193777+00:00
-- url     : https://prove2.me/submissions/d28e9160-9be9-4abe-bc8f-0dedce4185ed

import Mathlib
import Definitions.hex_35.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitEqPositiveSquaresTimesSelfAdjointStatement
import Definitions.hex_27.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfAdjointEndoRelatingHermitianFormsStatement
import Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianEndoMatrixRationalInLatticeBasisStatement
import Definitions.hex_7e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefRealGramPairHermitianFormsStatement
import Definitions.hex_87.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIdentityTransferToComplexMapStatement
import Definitions.hex_79.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormEqCombinationOfSelfAdjointIdentityStatement
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NsmulAevalMemLatticeOfIntRationalMatrixStatement
import Definitions.hex_c4.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenMultipleHermitianPositiveCombination
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.HermComb
namespace GlobalTheory.Desc.HermComb
theorem _root_.solution (q : ℚ) (D : ℕ) (h : q.den ∣ D) : ∃ m : ℤ, (D : ℚ) * q = m := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * q.num, ?_⟩
  push_cast
  rw [mul_comm (q.den : ℚ) k, mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num]
end GlobalTheory.Desc.HermComb
