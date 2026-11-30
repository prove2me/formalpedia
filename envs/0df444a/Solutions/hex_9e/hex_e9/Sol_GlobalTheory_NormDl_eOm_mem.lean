-- Prove2me | solution 1 for GlobalTheory.NormDl.eOm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:43:39.846511+00:00
-- url     : https://prove2.me/submissions/474bb739-cefc-4bc5-9bc6-1bb3591f164d

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_ac.hex_77.Thm_GlobalTheory_NormDl_eOm_mul_nat
import Theorems.hex_47.hex_01.Thm_GlobalTheory_NormDl_eOm_of_den
import Theorems.hex_47.hex_30.Thm_GlobalTheory_ThAdd_inv_pow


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
theorem _root_.solution (A : ValuationSubring Ω) (x : ℚ) : eOm ε x ∈ A := by
  have h : eOm ε x ^ x.den = 1 := by
    rw [← eOm_mul_nat, eOm_of_den]; rw [Rat.mul_den_eq_num]; simp
  rcases A.mem_or_inv_mem (eOm ε x) with hz | hz
  · exact hz
  · have h1 : eOm ε x * eOm ε x ^ (x.den - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel x.den_pos, h]
    rw [eq_inv_of_mul_eq_one_left h1, ← _root_.inv_pow]
    exact pow_mem hz _
end GlobalTheory.NormDl
