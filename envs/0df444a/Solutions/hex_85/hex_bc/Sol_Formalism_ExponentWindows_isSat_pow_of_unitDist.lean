-- Prove2me | solution 1 for Formalism.ExponentWindows.isSat_pow_of_unitDist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:34:07.839142+00:00
-- url     : https://prove2.me/submissions/6b22ac18-863c-427f-af6a-298419243c12

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.ExponentWindows
open PowerSeries
section Scalar
variable {O : Type} [CommRing O] [IsDomain O]
end Scalar
section DVR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
private lemma prime_C_lemma (ϖ : O) (hϖ : Irreducible ϖ) : Prime (C ϖ : PowerSeries O) := by
  haveI hmax : (Ideal.span {ϖ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  haveI : (Ideal.span {ϖ}).IsPrime := hmax.isPrime
  have key : ∀ f : PowerSeries O,
      C ϖ ∣ f ↔ PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) f = 0 := by
    intro f
    constructor
    · rintro ⟨g, rfl⟩
      rw [map_mul, PowerSeries.map_C,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ϖ), map_zero, zero_mul]
    · intro hf
      have hc : ∀ n, ∃ a, a * ϖ = PowerSeries.coeff (R := O) n f := fun n => by
        have h1 := congrArg (PowerSeries.coeff (R := O ⧸ Ideal.span {ϖ}) n) hf
        rw [PowerSeries.coeff_map, map_zero] at h1
        exact Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
      choose g hg using hc
      refine ⟨PowerSeries.mk g, ?_⟩
      ext n
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hg n, mul_comm]
  refine ⟨?_, ?_, fun a b hab => ?_⟩
  · intro h0
    apply hϖ.ne_zero
    simpa using congrArg (PowerSeries.constantCoeff (R := O)) h0
  · intro hu
    exact hϖ.not_isUnit (by simpa using hu.map (PowerSeries.constantCoeff (R := O)))
  · rw [key, key]
    rw [key, map_mul] at hab
    exact mul_eq_zero.mp hab
end DVR
section Linear
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
end Linear
section Quot
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
end Quot
section Decomp
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
end Decomp
section Main
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
end Main
section Proof
end Proof
end Formalism.ExponentWindows
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (d : ℕ) (p : PowerSeries O)
    (hp : UnitDist ϖ d p) (k : ℕ) : IsSat ϖ (p ^ k) := by
  have hpr := prime_C_lemma ϖ hϖ
  obtain ⟨u, E, hu, hE, -, rfl⟩ := hp
  have hnd : ¬ (C ϖ ∣ (u * (E : PowerSeries O)) ^ k) := by
    intro h
    have h1 : C ϖ ∣ (E : PowerSeries O) := by
      rcases hpr.dvd_or_dvd (hpr.dvd_of_dvd_pow h) with h2 | h2
      · exact absurd (isUnit_of_dvd_unit h2 hu) hpr.not_unit
      · exact h2
    obtain ⟨g, hg⟩ := h1
    have h3 := congrArg (PowerSeries.coeff (R := O) E.natDegree) hg
    rw [Polynomial.coeff_coe, PowerSeries.coeff_C_mul, hE.monic.coeff_natDegree] at h3
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨_, h3⟩)
  intro N
  induction N with
  | zero =>
    intro z h
    simpa using h
  | succ N ih =>
    intro z h
    apply ih z
    obtain ⟨t, ht⟩ := h
    have e1 : C (ϖ ^ (N + 1)) = C ϖ * C (ϖ ^ N) := by rw [pow_succ', map_mul]
    rw [e1] at ht
    have hdiv : C ϖ ∣ (u * (E : PowerSeries O)) ^ k * t := by
      rw [← ht, mul_assoc]
      exact dvd_mul_right _ _
    rcases hpr.dvd_or_dvd hdiv with h2 | ⟨t', rfl⟩
    · exact absurd h2 hnd
    · refine ⟨t', ?_⟩
      have e2 : C ϖ * (C (ϖ ^ N) * z) = C ϖ * ((u * (E : PowerSeries O)) ^ k * t') := by
        linear_combination ht
      exact mul_left_cancel₀ hpr.ne_zero e2
end Formalism.ExponentWindows
