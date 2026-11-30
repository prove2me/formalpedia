-- Prove2me | solution 1 for GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate.norm_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:23:18.970377+00:00
-- url     : https://prove2.me/submissions/a82e7a99-67fa-4091-ba2e-2a55898fc6fa

import Mathlib
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplDescCompl
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Theorems.hex_48.hex_ba.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_norm_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus
open scoped Pointwise Matrix
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (φ : O →+* Qbar l)
  (hφ : ∀ z : ℤ_[l], φ (algebraMap ℤ_[l] O z) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l]))
include hφ
namespace GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) : ‖φ ϖ‖ < 1 := by
  have hl : ‖φ (l : O)‖ < 1 := by
    have := hφ (l : ℤ_[l])
    rw [map_natCast] at this
    rw [this, norm_algebraMap']
    exact_mod_cast (PadicInt.norm_lt_one_iff_dvd (l : ℤ_[l])).2 dvd_rfl
  have hl0 : (l : O) ≠ 0 := by
    intro h
    have : φ (l : O) = 0 := by rw [h, map_zero]
    rw [map_natCast] at this
    exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast this)
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hϖ
  rw [hu, map_mul, norm_mul, norm_unit φ hφ, one_mul, map_pow, norm_pow] at hl
  by_contra h
  exact absurd hl (not_lt.2 (one_le_pow₀ (not_lt.1 h)))
end GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
