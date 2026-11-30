-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.mem_Gam_of_PP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:49.062668+00:00
-- url     : https://prove2.me/submissions/91c58cec-919d-4f18-83db-85664425cdd4

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_78.hex_a9.Thm_GlobalTheory_KZ_StabHecke_isCoprime_of_dvd_sub_one
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_StabHecke_mem_Gam_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.StabHecke
theorem _root_.solution (N l : ℕ) (g : SL(2, ℤ)) (α m : Matrix (Fin 2) (Fin 2) ℤ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * α = m) (hα : PP N l α) (hm : PP N l m) : g ∈ Gam N l := by
  refine mem_Gam_of_mul N l g α m h hα.2.1 hα.2.2.1 (isCoprime_of_dvd_sub_one hα.1) hα.2.2.2 ?_ hm.2.1 hm.2.2.1
  have e : m 0 0 - α 0 0 = (m 0 0 - 1) - (α 0 0 - 1) := by ring
  rw [e]; exact dvd_sub hm.1 hα.1
end GlobalTheory.KZ.StabHecke
