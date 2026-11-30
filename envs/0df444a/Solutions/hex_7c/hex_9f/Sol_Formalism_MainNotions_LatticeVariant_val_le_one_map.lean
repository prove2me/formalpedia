-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.val_le_one_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:31.591725+00:00
-- url     : https://prove2.me/submissions/a8047c3b-1c33-45f9-b499-6b5ba141249c

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_7d.hex_55.Thm_Formalism_MainNotions_LatticeVariant_val_le_one_of_isIntegral
import Theorems.hex_eb.hex_1d.Thm_Formalism_MainNotions_LatticeVariant_exists_rep
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open Polynomial Pointwise
variable {R F Ω : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution [Algebra.IsAlgebraic F Ω] (A : ValuationSubring Ω) (P : Ideal R) [P.IsPrime]
    (hR : ∀ r : R, A.valuation (algebraMap R Ω r) ≤ 1)
    (hP : ∀ r : R, A.valuation (algebraMap R Ω r) < 1 ↔ r ∈ P) (τ : Ω ≃ₐ[F] Ω)
    (hτ : ∀ b : integralClosure R Ω, A.valuation (τ (b : Ω)) < 1 ↔ A.valuation (b : Ω) < 1)
    {x : Ω} (hx : A.valuation x ≤ 1) : A.valuation (τ x) ≤ 1 := by
  obtain ⟨b, s, hs, hsx⟩ := exists_rep F A P hP hx
  have hi : ∀ b : integralClosure R Ω, A.valuation (τ (b : Ω)) ≤ 1 := fun b =>
    val_le_one_of_isIntegral A hR ((b.2 : IsIntegral R (b : Ω)).map (τ.toAlgHom.restrictScalars R))
  have h1 : A.valuation (τ (s : Ω)) = 1 :=
    le_antisymm (hi s) (not_lt.1 fun h => hs ((hτ s).1 h))
  have h2 : τ (s : Ω) * τ x = τ (b : Ω) := by rw [← map_mul, hsx]
  have h3 := congrArg A.valuation h2
  rw [map_mul, h1, one_mul] at h3
  rw [h3]
  exact hi b
end Formalism.MainNotions.LatticeVariant
