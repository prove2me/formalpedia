-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Published.isHilbertClassField_hilbertClassField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:33:36.679211+00:00
-- url     : https://prove2.me/submissions/b7dea62d-5e4f-426d-8137-c86b40d4962f

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
import Theorems.hex_64.hex_f3.Thm_GlobalTheory_CompanionTheory_Published_isUnramifiedAbelian_hilbertClassField
import Theorems.hex_ad.hex_78.Thm_GlobalTheory_CompanionTheory_Published_isUnramifiedEverywhere_of_isUnramifiedAbelian
import Theorems.hex_d7.hex_e8.Thm_GroundTheory_Global_le_hilbertClassField_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GlobalTheory.CompanionTheory.Published
theorem _root_.solution [IsTotallyComplex K] :
    GlobalTheory.Published.IsHilbertClassField (hilbertClassField K ℂ) := by
  refine ⟨isUnramifiedAbelian_hilbertClassField, fun M hM => ?_⟩
  have := hM.1
  have := hM.2.1
  have : NumberField M := NumberField.of_module_finite K _
  exact (le_hilbertClassField_iff K ℂ M).2 (isUnramifiedEverywhere_of_isUnramifiedAbelian hM)
end GlobalTheory.CompanionTheory.Published
