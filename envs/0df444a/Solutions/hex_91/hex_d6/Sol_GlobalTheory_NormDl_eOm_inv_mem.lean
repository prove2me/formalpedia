-- Prove2me | solution 1 for GlobalTheory.NormDl.eOm_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:26.238508+00:00
-- url     : https://prove2.me/submissions/3f5170d5-103c-4632-bfe0-3f51985719ba

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_9e.hex_e9.Thm_GlobalTheory_NormDl_eOm_mem
import Theorems.hex_99.hex_7e.Thm_GlobalTheory_NormDl_eOm_neg_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution (A : ValuationSubring Ω) (x : ℚ) : (eOm ε x)⁻¹ ∈ A := by
  rw [← eq_inv_of_mul_eq_one_left (eOm_neg_mul ε x)]
  exact eOm_mem ε A _
end GlobalTheory.NormDl
