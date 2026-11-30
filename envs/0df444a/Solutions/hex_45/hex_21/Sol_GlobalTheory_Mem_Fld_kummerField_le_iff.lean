-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.kummerField_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:03.88606+00:00
-- url     : https://prove2.me/submissions/416810e4-0c2a-4093-8771-dcac697452fc

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Theorems.hex_05.hex_a8.Thm_GlobalTheory_Mem_Fld_imField_le_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld
variable {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ)
namespace GlobalTheory.Mem.Fld
theorem _root_.solution {h : ℕ} {M : IntermediateField ℚ ℂ} : kummerField φ h ≤ M ↔
    (∀ x, φ x ∈ M) ∧ rootOne h ∈ M ∧ ∀ y ∈ powIdealElts E h, ∀ z : ℂ, z ^ h = φ y → z ∈ M := by
  rw [kummerField, sup_le_iff, sup_le_iff, imField_le_iff, cycField_le_iff, IntermediateField.adjoin_le_iff, and_assoc]
  exact and_congr_right' (and_congr_right' ⟨fun H y hy z hz => H ⟨y, hy, hz⟩, fun H z ⟨y, hy, hz⟩ => H y hy z hz⟩)
end GlobalTheory.Mem.Fld
