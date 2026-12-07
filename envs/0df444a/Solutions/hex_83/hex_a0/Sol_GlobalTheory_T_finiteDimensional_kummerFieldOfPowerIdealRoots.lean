-- Prove2me | solution 1 for GlobalTheory.T.finiteDimensional_kummerFieldOfPowerIdealRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:26:09.629611+00:00
-- url     : https://prove2.me/submissions/5984577d-fbff-4397-b21d-7c77bab9ecbf

import Mathlib
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRoots
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_62.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRootsStatement
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_Mem_FieldsEx_finiteDimensional_kummerField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (φ : E →+* ℂ) (h : ℕ), h ≠ 0 → FiniteDimensional ℚ (kummerField φ h) := by
  first | exact @GlobalTheory.Mem.FieldsEx.finiteDimensional_kummerField | exact GlobalTheory.Mem.FieldsEx.finiteDimensional_kummerField | (intros; apply GlobalTheory.Mem.FieldsEx.finiteDimensional_kummerField <;> assumption)
end _root_.GlobalTheory.T
