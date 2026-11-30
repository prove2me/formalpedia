-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.kummerField_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:30:23.891947+00:00
-- url     : https://prove2.me/submissions/09686f65-3fef-4605-bf7e-9fa9bb4099a8

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Theorems.hex_f4.hex_53.Thm_GlobalTheory_Mem_Fld_imField_le_kummerField
import Theorems.hex_f2.hex_2b.Thm_GlobalTheory_Mem_Fld_cycField_le_kummerField
import Theorems.hex_7e.hex_63.Thm_GlobalTheory_Mem_Fld_pow_mem_powIdealElts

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
theorem _root_.solution {h h' : ℕ} (h0 : h' ≠ 0) (hd : h ∣ h') : kummerField φ h ≤ kummerField φ h' := by
  refine sup_le (sup_le (imField_le_kummerField φ _) ((cycField_mono h0 hd).trans (cycField_le_kummerField φ _))) ?_
  obtain ⟨k, rfl⟩ := hd
  rw [IntermediateField.adjoin_le_iff]
  rintro z ⟨y, hy, hz⟩
  exact mem_kummerField φ (pow_mem_powIdealElts hy k) (by rw [pow_mul, hz, map_pow])
end GlobalTheory.Mem.Fld
