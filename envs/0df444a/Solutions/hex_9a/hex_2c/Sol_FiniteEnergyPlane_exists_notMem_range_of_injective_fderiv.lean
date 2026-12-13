-- Prove2me | solution 1 for FiniteEnergyPlane.exists_notMem_range_of_injective_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:50:00.72889+00:00
-- url     : https://prove2.me/submissions/09254953-e3c2-43bf-9da5-09b84484f90f

import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology

/-- Near a point where its derivative is injective, a `C¹` map `ℂ → E` is not contained in the
range of a `C¹` curve: every neighbourhood contains a point mapped outside that range. -/
theorem exists_notMem_range_of_injective_fderiv_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℂ → E) (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ)
    (z : ℂ) (hf : ContDiffAt ℝ 1 f z) (hinj : Function.Injective (fderiv ℝ f z))
    (O : Set ℂ) (hO : O ∈ 𝓝 z) : ∃ y ∈ O, f y ∉ Set.range γ := by
  set D := fderiv ℝ f z with hD
  have hker : LinearMap.ker (D : ℂ →ₗ[ℝ] E) = ⊥ := LinearMap.ker_eq_bot.2 hinj
  obtain ⟨Lₗ, hL⟩ := LinearMap.exists_leftInverse_of_injective (D : ℂ →ₗ[ℝ] E) hker
  set L : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap Lₗ with hLdef
  have hLD : L.comp D = ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) := by
    ext1 v
    have := congrArg (fun g : ℂ →ₗ[ℝ] ℂ => g v) hL
    simpa [hLdef] using this
  have hs : HasStrictFDerivAt f D z := hf.hasStrictFDerivAt (by norm_num)
  have hg : HasStrictFDerivAt (fun y => L (f y))
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z := by
    rw [← hLD]; exact L.hasStrictFDerivAt.comp z hs
  have hmap := hg.map_nhds_eq_of_equiv
  have himg : (fun y => L (f y)) '' O ∈ 𝓝 (L (f z)) := by
    rw [← hmap]; exact image_mem_map hO
  have hdense : Dense (Set.range (fun t => L (γ t)))ᶜ :=
    (L.contDiff.comp hγ).dense_compl_range_of_finrank_lt_finrank
      (by rw [Module.finrank_self, Complex.finrank_real_complex]; norm_num)
  obtain ⟨p, hpi, hpc⟩ := hdense.inter_open_nonempty (interior ((fun y => L (f y)) '' O))
    isOpen_interior ⟨L (f z), mem_interior_iff_mem_nhds.2 himg⟩
  obtain ⟨y, hyO, rfl⟩ := interior_subset hpi
  refine ⟨y, hyO, ?_⟩
  rintro ⟨t, ht⟩
  exact hpc ⟨t, by simp only [ht]⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℂ → E) (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ)
    (z : ℂ) (hf : ContDiffAt ℝ 1 f z) (hinj : Function.Injective (fderiv ℝ f z))
    (O : Set ℂ) (hO : O ∈ 𝓝 z) : ∃ y ∈ O, f y ∉ Set.range γ :=
  exists_notMem_range_of_injective_fderiv_aux f γ hγ z hf hinj O hO
