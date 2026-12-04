-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eLpNorm_partials_le_halfPlane_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T11:38:47.930759+00:00
-- url     : https://prove2.me/submissions/391da24b-8142-4f02-9672-ea9bbc2dfd2b

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_e1.hex_96.Thm_FiniteEnergyPlane_exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem exists_eLpNorm_partials_le_halfPlane_of_isCompact_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (L : Submodule ℝ E)
    (S : Set (E →L[ℝ] E)) (hS : IsCompact S)
    (hSJ : ∀ J₀ ∈ S, J₀.comp J₀ = -ContinuousLinearMap.id ℝ E ∧
      IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ J₀ ∈ S, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  have hloc : ∀ A ∈ S, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ B : E →L[ℝ] E, ‖B - A‖ < δ →
      ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + B (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
    intro A hA
    obtain ⟨δ, hδ, C, hC⟩ :=
      exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt p hp L A (hSJ A hA).1 (hSJ A hA).2
    exact ⟨δ, hδ, max C 0, le_max_right _ _, fun B hB ξ h1 h2 h3 h4 h5 h6 =>
      (hC B hB ξ h1 h2 h3 h4 h5 h6).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)⟩
  choose! δ hδ C hC0 hC using hloc
  obtain ⟨t, htS, hcov⟩ := hS.elim_nhds_subcover (fun A => ball A (δ A))
    (fun A hA => ball_mem_nhds A (hδ A hA))
  refine ⟨∑ A ∈ t, C A, fun J₀ hJ₀ ξ h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨A, hAt, hJA⟩ : ∃ A ∈ t, J₀ ∈ ball A (δ A) := by simpa using hcov hJ₀
  refine (hC A (htS A hAt) J₀ (by rwa [mem_ball, dist_eq_norm] at hJA) ξ h1 h2 h3 h4 h5 h6).trans ?_
  gcongr
  exact Finset.single_le_sum (fun B hB => hC0 B (htS B hB)) hAt

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (L : Submodule ℝ E)
    (S : Set (E →L[ℝ] E)) (hS : IsCompact S)
    (hSJ : ∀ J₀ ∈ S, J₀.comp J₀ = -ContinuousLinearMap.id ℝ E ∧
      IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ J₀ ∈ S, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) :=
  exists_eLpNorm_partials_le_halfPlane_of_isCompact_aux p hp L S hS hSJ
