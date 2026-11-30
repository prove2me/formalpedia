-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.kummerField_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:11:36.021333+00:00
-- url     : https://prove2.me/submissions/7aceec22-aed6-48f5-958f-4cda93084b0f

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Theorems.hex_f4.hex_53.Thm_GlobalTheory_Mem_Fld_imField_le_kummerField
import Theorems.hex_45.hex_21.Thm_GlobalTheory_Mem_Fld_kummerField_le_iff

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
theorem _root_.solution : kummerField φ 1 = imField φ := by
  refine le_antisymm ((kummerField_le_iff φ).2 ⟨fun x => ⟨x, rfl⟩, ?_, fun y _ z hz => ⟨y, ?_⟩⟩)
    (imField_le_kummerField φ 1)
  · have h : rootOne 1 = 1 := (pow_one _).symm.trans (Complex.isPrimitiveRoot_exp 1 one_ne_zero).pow_eq_one
    exact h ▸ one_mem _
  · rw [pow_one] at hz
    exact hz.symm
end GlobalTheory.Mem.Fld
