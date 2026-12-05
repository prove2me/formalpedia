-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.mem_range_includeLeft_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:51.214104+00:00
-- url     : https://prove2.me/submissions/37534f6a-f20c-4ee5-955b-d210591b8448

import Mathlib
import Definitions.hex_a9.hex_2c.Def_WeilConjectures_HigherDirectImage_CurveExtAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.mem_range_includeLeft_of_isIntegral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace WeilConjectures.HigherDirectImage.Curve

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {C : Type u} [CommRing C] [Algebra R C] [Algebra.Smooth R C]

/-- A smooth algebra over an integrally closed domain is integrally closed in its generic fibre -/
theorem _root_.solution {x : C ⊗[R] K} (hx : IsIntegral C x) :
    ∃ c : C, c ⊗ₜ[R] (1 : K) = x := by
  obtain ⟨r, hr, c, hcx⟩ := exists_mul_eq_includeLeft (C := C) x
  set a := algebraMap R C r

  let J : Ideal C := Submodule.comap (LinearMap.mulLeft C c) (Ideal.span {a})
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨y, hy⟩ := exists_eq_mul_localization (K := K) 𝔪 hx hcx
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl y
    rw [IsScalarTower.algebraMap_apply R C, IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hy
    obtain ⟨t, ht⟩ := IsLocalization.exists_of_eq (M := 𝔪.primeCompl) hy
    have hmem : ((t : C) * s : C) ∈ J := by
      change c * (t * s) ∈ Ideal.span {a}
      rw [Ideal.mem_span_singleton']
      exact ⟨t * c', by linear_combination -ht⟩
    exact (𝔪.primeCompl.mul_mem t.2 s.2) (hJ𝔪 hmem)
  have h1 : (1 : C) ∈ J := hJ ▸ Submodule.mem_top
  change c * 1 ∈ Ideal.span {a} at h1
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp h1
  refine ⟨c', ?_⟩
  have hu : IsUnit (algebraMap R (C ⊗[R] K) r) := by
    rw [Algebra.TensorProduct.algebraMap_apply']
    exact (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr)).map
      (Algebra.TensorProduct.includeRight : K →ₐ[R] C ⊗[R] K)
  apply hu.mul_left_cancel
  rw [hcx, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    mul_comm, hc', mul_one]

end WeilConjectures.HigherDirectImage.Curve
end

end
