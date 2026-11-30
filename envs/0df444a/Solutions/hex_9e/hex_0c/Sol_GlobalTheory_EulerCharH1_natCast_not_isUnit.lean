-- Prove2me | solution 1 for GlobalTheory.EulerCharH1.natCast_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:43:38.785307+00:00
-- url     : https://prove2.me/submissions/f56de10d-0c72-460c-b77e-d7e513c7c127

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_2d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMutuallyDualStableLatticesStatement
import Definitions.hex_39.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeIndexGrowthStatement
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLatticeStatement
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1ReductionIndexBoundDualStatement
import Definitions.hex_54.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeRankGrowthStatement
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatumStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_65.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1DualPair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.EulerCharH1
namespace GlobalTheory.EulerCharH1
theorem _root_.solution (l : ℕ) [Fact l.Prime] (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
    (O : Type) [CommRing O] [Algebra O LL]
    (hint : ∀ x : LL, x ∈ Set.range (algebraMap O LL) ↔
      RingHom.IsIntegralElem ((algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l])) x) :
    ¬ IsUnit ((l : ℕ) : O) := by
  rintro ⟨u, hu⟩
  have hl0 : ((l : ℕ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hy : algebraMap O LL ((u⁻¹ : Oˣ) : O) = algebraMap ℚ_[l] LL (((l : ℕ) : ℚ_[l])⁻¹) := by
    rw [map_inv₀, map_natCast]
    have h1 : algebraMap O LL ((u⁻¹ : Oˣ) : O) * algebraMap O LL (u : O) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hu, map_natCast] at h1
    exact eq_inv_of_mul_eq_one_left h1
  obtain ⟨p, hpm, hp⟩ := (hint _).mp ⟨_, hy⟩
  rw [← Polynomial.hom_eval₂] at hp
  have hp' : p.eval₂ (algebraMap ℤ_[l] ℚ_[l]) (((l : ℕ) : ℚ_[l])⁻¹) = 0 :=
    (algebraMap ℚ_[l] LL).injective (by rw [hp, map_zero])
  have hI : IsIntegral ℤ_[l] (((l : ℕ) : ℚ_[l])⁻¹) := ⟨p, hpm, hp'⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
  have hlw : ((l : ℕ) : ℤ_[l]) * w = 1 := by
    apply IsFractionRing.injective ℤ_[l] ℚ_[l]
    rw [map_mul, hw, map_natCast, map_one, mul_inv_cancel₀ hl0]
  exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one _ hlw)
end GlobalTheory.EulerCharH1
