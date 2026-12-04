-- Prove2me | solution 1 for GlobalTheory.AdmChars.normal_kummerGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:09.064489+00:00
-- url     : https://prove2.me/submissions/f8d1e8e9-1245-4dfe-b59a-7047f9e71544

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_79.hex_9f.Thm_GlobalTheory_AdmChars_mem_kummerGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
omit [NumberField E]
namespace GlobalTheory.AdmChars
theorem _root_.solution (N : ℕ) (U : Set Eˣ) : (kummerGroup Ω N U).Normal := ⟨fun σ hσ g => by
  rw [mem_kummerGroup] at hσ ⊢
  rintro y ⟨u, hu, e⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ _ ⟨u, hu, by rw [← map_pow, e, AlgEquiv.commutes]⟩]
  exact g.apply_symm_apply y⟩
end GlobalTheory.AdmChars
