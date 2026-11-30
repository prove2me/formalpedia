-- Prove2me | solution 1 for GlobalTheory.kummer_dual_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:29:35.594238+00:00
-- url     : https://prove2.me/submissions/f8c94622-5f70-4453-bdd3-c342a7280ae0

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_19.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExtensionPrimeNotMapComapLeSq
import Theorems.hex_3c.hex_fa.Thm_GlobalTheory_kummer_aeval_mem_integralClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (A₀ K₀ F E : Type) [CommRing A₀] [IsDomain A₀] [Field K₀] [Algebra A₀ K₀]
    [IsFractionRing A₀ K₀] [Field F] [Field E] [Algebra K₀ F] [Algebra F E] [Algebra K₀ E]
    [IsScalarTower K₀ F E] [Algebra A₀ F] [Algebra A₀ E] [IsScalarTower A₀ K₀ F] [IsScalarTower A₀ K₀ E]
    [IsScalarTower A₀ F E] [FiniteDimensional K₀ F] [FiniteDimensional F E] [CharZero K₀]
    (N : ℕ) (hN : IsUnit (N : A₀)) (x : E) (u : A₀ˣ) (hx : x ^ N = algebraMap A₀ E u)
    (hgen : Algebra.adjoin F {x} = ⊤)
    (hF : ∀ y : F, (∀ z : F, IsIntegral A₀ z → Algebra.trace K₀ F (y * z) ∈ (algebraMap A₀ K₀).range) →
      IsIntegral A₀ y) :
    ∀ y : E, (∀ z : E, IsIntegral A₀ z → Algebra.trace K₀ E (y * z) ∈ (algebraMap A₀ K₀).range) →
      IsIntegral A₀ y := by
  intro y hy
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K₀ F).injective
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : Algebra.IsSeparable F E := inferInstance
  let C := integralClosure A₀ F
  haveI : IsFractionRing C F := IsIntegralClosure.isFractionRing_of_finite_extension A₀ K₀ F C
  haveI : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension K₀
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hxA : IsIntegral A₀ x := by
    refine ⟨X ^ N - Polynomial.C (u : A₀), monic_X_pow_sub_C _ hN0, ?_⟩
    simp [eval₂_sub, hx]
  have hxC : IsIntegral C x := hxA.tower_top
  have key := traceForm_dualSubmodule_adjoin C F hgen hxC

  have hymem : y ∈ (Algebra.traceForm F E).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin C {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, rfl⟩ := hz
    have hzA : IsIntegral A₀ (aeval x p) := kummer_aeval_mem_integralClosure hxA p
    rw [Algebra.traceForm_apply]
    have hw : IsIntegral A₀ (Algebra.trace F E (y * aeval x p)) := by
      apply hF
      intro c hc
      have : Algebra.trace F E (y * aeval x p) * c =
          Algebra.trace F E (y * (aeval x p * algebraMap F E c)) := by
        rw [mul_comm _ c, ← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]
        ring_nf
      rw [this, Algebra.trace_trace]
      exact hy _ (hzA.mul (hc.map (IsScalarTower.toAlgHom A₀ F E)))
    exact Submodule.mem_one.mpr ⟨⟨_, hw⟩, rfl⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hymem
  obtain ⟨z, hz, rfl⟩ := hymem
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨q, rfl⟩ := hz
  have hmin : minpoly F x = map (algebraMap C F) (minpoly C x) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hxC
  have hdvd : minpoly C x ∣ X ^ N - Polynomial.C (algebraMap A₀ C u) := by
    apply minpoly.isIntegrallyClosed_dvd hxC
    simp [hx, ← IsScalarTower.algebraMap_apply]
  obtain ⟨g, hg⟩ := hdvd
  have hder := congrArg (fun p => aeval x (derivative p)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, map_add, map_mul,
    minpoly.aeval, zero_mul, add_zero] at hder
  set d := aeval x (derivative (minpoly C x))
  let v : A₀ˣ := hN.unit * u
  have hinv : (aeval x (derivative (minpoly F x)))⁻¹ = aeval x g * x * algebraMap A₀ E (↑v⁻¹ : A₀) := by
    rw [hmin, derivative_map, aeval_map_algebraMap]
    apply inv_eq_of_mul_eq_one_right
    change d * _ = 1
    have h1 : d * aeval x g = (N : E) * x ^ (N - 1) := by rw [← hder]; simp
    have hv : ((v : A₀)) = (N : A₀) * u := by simp [v]
    calc d * (aeval x g * x * algebraMap A₀ E ↑v⁻¹)
        = (N : E) * (x ^ (N - 1) * x) * algebraMap A₀ E ↑v⁻¹ := by
          rw [← mul_assoc, ← mul_assoc, h1]; ring
      _ = algebraMap A₀ E ((v : A₀) * ↑v⁻¹) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0), hx, map_mul, hv, map_mul,
          map_natCast]
      _ = 1 := by simp
  rw [smul_eq_mul, hinv]
  refine IsIntegral.mul (IsIntegral.mul (kummer_aeval_mem_integralClosure hxA g) hxA) isIntegral_algebraMap
    |>.mul (kummer_aeval_mem_integralClosure hxA q)
end GlobalTheory
