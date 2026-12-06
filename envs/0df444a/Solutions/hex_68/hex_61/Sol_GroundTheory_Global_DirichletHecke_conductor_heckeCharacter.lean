-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.conductor_heckeCharacter
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:32:28.771154+00:00
-- url     : https://prove2.me/submissions/7c7c3451-be95-4012-9ea1-8f8c36973d20

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_9d.hex_d9.Thm_GroundTheory_Global_Circle_noSmallSubgroups
import Theorems.hex_03.hex_a4.Thm_GroundTheory_Global_DirichletHecke_asIdeal_pow_dvd_span_iff
import Theorems.hex_5d.hex_88.Thm_GroundTheory_Global_DirichletHecke_conductorExponentAt_heckeCharacter
import Theorems.hex_82.hex_32.Thm_GroundTheory_Global_DirichletHecke_exists_eq_span_natCast
import Theorems.hex_99.hex_4a.Thm_GroundTheory_Global_DirichletHecke_span_natCast_dvd_span_iff
import Theorems.hex_1b.hex_8d.Thm_GroundTheory_Global_IdeleClassGroup_continuous_mk
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Global_IdeleGroup_continuous_ofFinite
import Theorems.hex_14.hex_55.Thm_GroundTheory_Global_IdeleGroup_finite_support_conductorExponentAt
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Global_RationalSymbol_prime_placeOf
import Theorems.hex_6a.hex_c8.Thm_GroundTheory_Global_finprod_asIdeal_pow_dvd_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace HeckeCharacter
open IdeleGroup
variable (χ : HeckeCharacter K)
end HeckeCharacter
end
end GroundTheory.Global
end
section
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace HeckeCharacter
open IdeleGroup
variable (χ : HeckeCharacter K)
end HeckeCharacter
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem solution (hχ : χ.IsPrimitive) :
    (heckeCharacter χ).conductor = Ideal.span {(N : 𝓞 ℚ)} := by
  have hcont : Continuous ((heckeCharacter χ).toIdele.comp ofFinite) :=
    (heckeCharacter χ).continuous_toIdele.comp continuous_ofFinite
  have hfun : conductorExponentAt ((heckeCharacter χ).toIdele.comp ofFinite) =
      fun v ↦ N.factorization (prime v) :=
    funext (conductorExponentAt_heckeCharacter χ hχ)
  have hsupp : (Function.support fun v : HeightOneSpectrum (𝓞 ℚ) ↦ N.factorization (prime v)).Finite := by
    rw [← hfun]
    exact finite_support_conductorExponentAt Circle.noSmallSubgroups _ hcont
  have hcond : (heckeCharacter χ).conductor =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal ^ N.factorization (prime v) := by
    rw [HeckeCharacter.conductor, IdeleGroup.conductor, hfun]
  obtain ⟨m, hm⟩ := exists_eq_span_natCast (heckeCharacter χ).conductor
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply (heckeCharacter χ).conductor_ne_bot
    rw [hm, Nat.cast_zero, Ideal.span_singleton_eq_bot]
  have hN0 : Ideal.span {(N : 𝓞 ℚ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact NeZero.ne N

  have hle := (finprod_asIdeal_pow_dvd_iff hsupp (heckeCharacter χ).conductor_ne_bot).1
    (hcond ▸ dvd_rfl)
  have hNm : N ∣ m := by
    refine (Nat.factorization_le_iff_dvd (NeZero.ne N) hm0).1 fun q ↦ ?_
    by_cases hq : q.Prime
    · have hv := prime_placeOf (⟨q, hq⟩ : Nat.Primes)
      have h1 := pow_dvd_of_le_multiplicity (hle (placeOf ⟨q, hq⟩))
      rw [hm, asIdeal_pow_dvd_span_iff, hv] at h1
      exact (hq.pow_dvd_iff_le_factorization hm0).1 h1
    · rw [Nat.factorization_eq_zero_of_not_prime N hq]
      exact Nat.zero_le _

  have hdvd : (heckeCharacter χ).conductor ∣ Ideal.span {(N : 𝓞 ℚ)} := by
    rw [hcond]
    refine (finprod_asIdeal_pow_dvd_iff hsupp hN0).2 fun v ↦ ?_
    refine (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hN0).le_multiplicity_of_pow_dvd ?_
    rw [asIdeal_pow_dvd_span_iff]
    exact Nat.ordProj_dvd N (prime v)
  rw [hm, span_natCast_dvd_span_iff] at hdvd
  rw [hm, Nat.dvd_antisymm hdvd hNm]
