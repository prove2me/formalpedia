-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.pow_mem_powIdealElts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:09:42.394397+00:00
-- url     : https://prove2.me/submissions/19f9e797-255c-4060-9ab0-169ea4756b7c

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex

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
theorem _root_.solution {h : ℕ} {y : E} (hy : y ∈ powIdealElts E h) (k : ℕ) :
    y ^ k ∈ powIdealElts E (h * k) := by
  obtain ⟨h0, 𝔞, ha⟩ := hy
  exact ⟨pow_ne_zero _ h0, 𝔞, by rw [← FractionalIdeal.spanSingleton_pow, ha, pow_mul]⟩
end GlobalTheory.Mem.Fld
