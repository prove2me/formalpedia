-- Prove2me | solution 1 for GlobalTheory.UnrCycExt.fix_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:34:51.548568+00:00
-- url     : https://prove2.me/submissions/30c986f5-ed59-40fb-8a0c-7bc52adb6ae1

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicRingEquivAdicCompletionPlaceUnramifiedDegreStatement
import Definitions.hex_20.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfRootCongrOfDerivUnitStatement
import Definitions.hex_1c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowApplySubPowLtOneStatement
import Definitions.hex_21.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotMemSqOfDerivativeStatement
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotientEqOfPowSubSelfMemStatement
import Definitions.hex_ed.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLeStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexOfRootQuadraticNegDiscStatement
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionUnramifiedAtOnePlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
noncomputable section
open GlobalTheory GlobalTheory.UnrCycExt
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.UnrCycExt
theorem _root_.solution {E : Type} [Field E] [Algebra E Ω] (β : Ω) (hβ : IsIntegral E β) (τ : Ω ≃ₐ[E] Ω)
    (hτ : τ β = β) : ∀ x ∈ IntermediateField.adjoin E ({β} : Set Ω), τ x = x := by
  intro x hx
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβ.isAlgebraic] at hx
  have hle : Algebra.adjoin E ({β} : Set Ω) ≤ AlgHom.equalizer (τ : Ω →ₐ[E] Ω) (AlgHom.id E Ω) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hτ)
  exact hle hx
end GlobalTheory.UnrCycExt
