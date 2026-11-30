-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.eigUnitInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:59.3989+00:00
-- url     : https://prove2.me/submissions/9ddaeffa-1532-4bfd-a445-e05cfc75eb0e

import Mathlib
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Definitions.hex_57.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_EigUnitInt
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap


section
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
private theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.eigenvalue_integral_of_finite
    {O K : Type*} [CommRing O] [Field K] [Algebra O K] {M : Type*} [AddCommGroup M] [Module O M]
    [Module.Finite O M] (T : Module.End O M) (μ : K) (y : K ⊗[O] M) (hy : y ≠ 0)
    (h : T.baseChange K y = μ • y) : IsIntegral O μ := by
  obtain ⟨p, hp, hT⟩ := LinearMap.exists_monic_and_aeval_eq_zero O T
  have key : ∀ q : Polynomial O,
      (Polynomial.aeval T q).baseChange K y = (Polynomial.aeval μ q) • y := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        LinearMap.baseChange_smul, LinearMap.baseChange_one, LinearMap.smul_apply,
        Module.End.one_apply, algebraMap_smul]
    | add p q hp hq =>
      rw [map_add, map_add, LinearMap.baseChange_add, LinearMap.add_apply, hp, hq, add_smul]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval T), map_mul (Polynomial.aeval μ),
        Polynomial.aeval_X, Polynomial.aeval_X, LinearMap.baseChange_mul, Module.End.mul_apply,
        h, map_smul, ih, smul_smul, mul_comm]
  have h0 := key p
  rw [hT, LinearMap.baseChange_zero, LinearMap.zero_apply] at h0
  have h1 : Polynomial.aeval μ p = 0 := (smul_eq_zero.mp h0.symm).resolve_right hy
  exact ⟨p, hp, by rwa [Polynomial.aeval_def] at h1⟩
end

set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {O K : Type*} [CommRing O] [Field K] [Algebra O K] {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M] (U V e : Module.End O M), V * U * e = e → ∀ (μ : K) (y : K ⊗[O] M), y ≠ 0 → e.baseChange K y = y → U.baseChange K y = μ • y → μ ≠ 0 ∧ IsIntegral O μ ∧ IsIntegral O μ⁻¹ := by
  intro O K _ _ _ M _ _ _ U V e hVU μ y hy he hU
  have h1 : μ • V.baseChange K y = y := by
    have h := congrArg (fun f : Module.End O M => f.baseChange K y) hVU
    simp only [LinearMap.baseChange_mul, Module.End.mul_apply] at h
    rwa [he, hU, map_smul] at h
  have hμ : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    exact hy h1.symm
  have h2 : V.baseChange K y = μ⁻¹ • y := by
    conv_rhs => rw [← h1]
    rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
  exact ⟨hμ, UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.eigenvalue_integral_of_finite U μ y hy hU,
    UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.eigenvalue_integral_of_finite V μ⁻¹ y hy h2⟩
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
