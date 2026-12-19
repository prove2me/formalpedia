-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarMap_cylJet2_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:09:44.63045+00:00
-- url     : https://prove2.me/submissions/a4679704-870f-4b44-a3a7-17f2b883c52b

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace CZ

lemma ae_good (Γ₀ : Finset ℂ) :
    ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 ∧ z ∉ (Γ₀ : Set ℂ) := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h1 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 :=
    ae_restrict_mem measurableSet_ball
  have h2 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∉ (Γ₀ : Set ℂ) := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using Γ₀.finite_toSet.measure_zero volume
  filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1, hz2⟩

/-- The pointwise jet vanishes where the defect of the graph vanishes on a neighbourhood. -/
lemma jet_zero (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (z : ℂ)
    (hv : ContDiffAt ℝ ∞ v z)
    (hG : ∀ᶠ y in 𝓝 z, graphDbarPoint Φ Jt (y, v y, iteratedFDeriv ℝ 1 v y) = 0) :
    graphDbarJet Φ Jt Γ₀ z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z) = 0 := by
  have h0 : graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z) = 0 := hG.self_of_nhds
  have hD : (fderiv ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)).comp
      ((ContinuousLinearMap.id ℝ ℂ).prod
        ((continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 v z)).prod
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ
            (iteratedFDeriv ℝ 2 v z)))) = 0 := by
    by_cases hd : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)
    · have e1 : HasFDerivAt v (continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 v z)) z := by
        have : continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 v z) = fderiv ℝ v z := by
          ext y; simp [iteratedFDeriv_one_apply]
        rw [this]
        exact (hv.differentiableAt (by simp)).hasFDerivAt
      have e2 : HasFDerivAt (iteratedFDeriv ℝ 1 v)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ
            (iteratedFDeriv ℝ 2 v z)) z := by
        have h : continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ
            (iteratedFDeriv ℝ 2 v z) = fderiv ℝ (iteratedFDeriv ℝ 1 v) z := by
          rw [iteratedFDeriv_succ_eq_comp_left]; simp
        rw [h]
        exact (hv.differentiableAt_iteratedFDeriv (by simp)).hasFDerivAt
      have e3 := hd.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (e1.prodMk e2))
      refine e3.unique ?_
      refine (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq ?_
      filter_upwards [hG] with y hy using hy
    · rw [fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.zero_comp]
  unfold graphDbarJet
  simp only [h0, hD, smul_zero, add_zero]
  ext x <;> simp

end CZ

open CZ in
theorem graphDbarMap_cylJet2_eq_zero_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ)
    (h0 : MemLp v 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀))
    (h2 : MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀))
    (hG : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z) = 0) :
    graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) = 0 := by
  have hΓo : IsOpen (Γ₀ : Set ℂ)ᶜ := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hj : cylJet2 Γ₀ v = (h0.toLp _, h1.toLp _, h2.toLp _) := by
    unfold cylJet2 cylLpOrZero
    rw [dif_pos h0, dif_pos h1, dif_pos h2]
  have key : ∀ᵐ z ∂(cylDiskMeasure Γ₀), graphDbarJet Φ Jt Γ₀ z ((cylJet2 Γ₀ v).1 z)
      ((cylWeight Γ₀ z)⁻¹ • (cylJet2 Γ₀ v).2.1 z)
      (((cylWeight Γ₀ z)⁻¹) ^ 2 • (cylJet2 Γ₀ v).2.2 z) = 0 := by
    rw [hj]
    filter_upwards [ae_good Γ₀, h0.coeFn_toLp, h1.coeFn_toLp, h2.coeFn_toLp] with z hz e0 e1 e2
    have hw : cylWeight Γ₀ z ≠ 0 := Finset.prod_ne_zero_iff.2 fun ζ hζ =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hz.2 (h ▸ hζ))
    simp only [e0, e1, e2]
    rw [smul_smul, inv_mul_cancel₀ hw, one_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hw, one_pow,
      one_smul]
    refine jet_zero Φ Jt Γ₀ v z (hv.contDiffAt (hΓo.mem_nhds hz.2)) ?_
    filter_upwards [isOpen_ball.mem_nhds hz.1, hΓo.mem_nhds hz.2] with y hy1 hy2
      using hG y ⟨hy1, hy2⟩
  have hz : ∀ {X : Type} [NormedAddCommGroup X] (f : ℂ → X), (∀ᵐ z ∂(cylDiskMeasure Γ₀), f z = 0) →
      cylLpOrZero Γ₀ f = 0 := by
    intro X _ f hf
    unfold cylLpOrZero
    split_ifs with h
    · exact (Lp.eq_zero_iff_ae_eq_zero).2 (h.coeFn_toLp.trans hf)
    · rfl
  unfold graphDbarMap
  refine Prod.ext (hz _ ?_) (hz _ ?_)
  · filter_upwards [key] with z h using congrArg Prod.fst h
  · filter_upwards [key] with z h using congrArg Prod.snd h

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ)
    (h0 : MemLp v 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀))
    (h2 : MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀))
    (hG : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z) = 0) :
    graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) = 0 :=
  graphDbarMap_cylJet2_eq_zero_aux Φ Jt Γ₀ v hv h0 h1 h2 hG
