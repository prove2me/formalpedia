-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarMap_zero_of_isJHolomorphicOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:17:02.622411+00:00
-- url     : https://prove2.me/submissions/7cb65e47-bfe9-4e32-ad5b-9aa4ac79f351

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting



/-!
# Kreg child C: the graph Cauchy–Riemann map vanishes on the zero jet of a holomorphic base
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KRGZ

lemma cylLpOrZero_eq_zero {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : f =ᵐ[cylDiskMeasure Γ₀] 0) : cylLpOrZero Γ₀ f = 0 := by
  have hm : MemLp f 4 (cylDiskMeasure Γ₀) := MemLp.zero.ae_eq hf.symm
  rw [cylLpOrZero, dif_pos hm]
  exact (Lp.eq_zero_iff_ae_eq_zero).2 (hm.coeFn_toLp.trans hf)

lemma ae_mem (Γ₀ : Finset ℂ) : ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
  have h1 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    have ha : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 :=
      ae_restrict_mem measurableSet_ball
    have hb : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∉ (Γ₀ : Set ℂ) := by
      have hc : (volume : Measure ℂ) (Γ₀ : Set ℂ) = 0 := (Γ₀.finite_toSet).measure_zero _
      exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hc)
    filter_upwards [ha, hb] with z hz1 hz2 using ⟨hz1, hz2⟩
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

end KRGZ

open KRGZ in
/-- The graph Cauchy–Riemann map of `Φ` for `Jt` vanishes on the zero jet when the zero section of
`Φ` is a `Jt`-holomorphic map `u₀` on the punctured open disk, `Φ` has bijective derivative along
the zero section there, and `Jt` squares to `-1` along `u₀`. -/
theorem graphDbarMap_zero_of_isJHolomorphicOn_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΦ : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      DifferentiableAt ℝ Φ (z, 0) ∧ Function.Bijective (fderiv ℝ Φ (z, 0)))
    (hΦ0 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Φ (z, 0) = u₀ z)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      (Jt (u₀ z)).comp (Jt (u₀ z)) = -ContinuousLinearMap.id ℝ (V 1))
    (hu : JHolomorphic.IsJHolomorphicOn Jt (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) u₀) :
    graphDbarMap Φ Jt Γ₀ 0 = 0 := by
  set O : Set ℂ := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hO
  have hOo : IsOpen O := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  -- the defect vanishes on the zero section
  have hG : ∀ z ∈ O, graphDbarPoint Φ Jt (z, 0, 0) = 0 := by
    intro z hz
    obtain ⟨hd, hbij⟩ := hΦ z hz
    set D := fderiv ℝ Φ (z, 0) with hD
    have hev : (fun z' => Φ (z', 0)) =ᶠ[𝓝 z] u₀ :=
      Filter.eventually_of_mem (hOo.mem_nhds hz) fun z' hz' => hΦ0 z' hz'
    have hinl : HasFDerivAt (fun z' : ℂ => ((z', 0) : ℂ × ℂ))
        (ContinuousLinearMap.inl ℝ ℂ ℂ) z := hasFDerivAt_prodMk_left z 0
    have hc : HasFDerivAt (fun z' => Φ (z', 0)) (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
      hd.hasFDerivAt.comp z hinl
    have hu' : HasFDerivAt u₀ (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z := hc.congr_of_eventuallyEq hev.symm
    have hdu : ∀ a : ℂ, fderiv ℝ u₀ z a = D (a, 0) := fun a => by
      rw [hu'.fderiv]; rfl
    have hdb := (hu z hz).2
    rw [JHolomorphic.dbarJ, hdu, hdu] at hdb
    have hJI : Jt (u₀ z) (D (1, 0)) = D (Complex.I, 0) := by
      have h1 : D (1, 0) = -(Jt (u₀ z) (D (Complex.I, 0))) := eq_neg_of_add_eq_zero_left hdb
      have h2 := congrArg (fun T : V 1 →L[ℝ] V 1 => T (D (Complex.I, 0))) (hJ z hz)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply] at h2
      rw [h1, map_neg, h2, neg_neg]
    let e : (ℂ × ℂ) ≃L[ℝ] V 1 := (LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv
    have he : (e : (ℂ × ℂ) →L[ℝ] V 1) = D := rfl
    have hinv : D.inverse (D (Complex.I, 0)) = (Complex.I, 0) := by
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply _
    simp only [graphDbarPoint, map_zero, ContinuousLinearMap.zero_apply]
    rw [← hD, hΦ0 z hz, hJI, hinv]
    simp
  -- the jet vanishes on the zero section
  have hjet : ∀ z ∈ O, graphDbarJet Φ Jt Γ₀ z 0 0 0 = 0 := by
    intro z hz
    have hDG : (fderiv ℝ (graphDbarPoint Φ Jt) (z, 0, 0)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod
          ((continuousMultilinearCurryFin1 ℝ ℂ ℂ (0 : ℂ [×1]→L[ℝ] ℂ)).prod
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ
              (0 : ℂ [×2]→L[ℝ] ℂ)))) = 0 := by
      have hz0 : (continuousMultilinearCurryFin1 ℝ ℂ ℂ (0 : ℂ [×1]→L[ℝ] ℂ)) = 0 :=
        LinearIsometryEquiv.map_zero _
      have hz1 : (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ
          (0 : ℂ [×2]→L[ℝ] ℂ)) = 0 := LinearIsometryEquiv.map_zero _
      rw [hz0, hz1]
      by_cases hd : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, 0, 0)
      · have hi := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk ((hasFDerivAt_const (0 : ℂ) z).prodMk
          (hasFDerivAt_const (0 : ℂ [×1]→L[ℝ] ℂ) z))
        have h1 := hd.hasFDerivAt.comp z hi
        have hev : (graphDbarPoint Φ Jt ∘ fun x : ℂ =>
            (id x, (fun _ : ℂ => (0 : ℂ)) x, (fun _ : ℂ => (0 : ℂ [×1]→L[ℝ] ℂ)) x))
            =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (hOo.mem_nhds hz) fun z' hz' => hG z' hz'
        have h2 := (hasFDerivAt_const (0 : ℂ) z (𝕜 := ℝ)).congr_of_eventuallyEq hev
        exact h1.unique h2
      · rw [fderiv_zero_of_not_differentiableAt hd]
        exact ContinuousLinearMap.zero_comp _
    rw [LinearIsometryEquiv.map_zero, LinearIsometryEquiv.map_zero] at hDG
    have hsr : (fderiv ℝ (cylWeight Γ₀) z).smulRight (0 : ℂ) = 0 := by
      ext; simp
    simp only [graphDbarJet, map_zero, hG z hz, hDG, hsr, smul_zero, add_zero,
      LinearIsometryEquiv.map_zero]
    rfl
  -- assemble
  have h0 : ∀ᵐ z ∂(cylDiskMeasure Γ₀),
      ((0 : CylJet2 Γ₀).1 z = 0 ∧ (0 : CylJet2 Γ₀).2.1 z = 0 ∧ (0 : CylJet2 Γ₀).2.2 z = 0) ∧
        z ∈ O := by
    filter_upwards [Lp.coeFn_zero ℂ 4 (cylDiskMeasure Γ₀),
      Lp.coeFn_zero (ℂ [×1]→L[ℝ] ℂ) 4 (cylDiskMeasure Γ₀),
      Lp.coeFn_zero (ℂ [×2]→L[ℝ] ℂ) 4 (cylDiskMeasure Γ₀), ae_mem Γ₀] with z h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  have hj : ∀ᵐ z ∂(cylDiskMeasure Γ₀), graphDbarJet Φ Jt Γ₀ z ((0 : CylJet2 Γ₀).1 z)
      ((cylWeight Γ₀ z)⁻¹ • (0 : CylJet2 Γ₀).2.1 z)
      (((cylWeight Γ₀ z)⁻¹) ^ 2 • (0 : CylJet2 Γ₀).2.2 z) = 0 := by
    filter_upwards [h0] with z ⟨⟨h1, h2, h3⟩, h4⟩
    have key : ∀ (a : ℂ) (b : ℂ [×1]→L[ℝ] ℂ) (c : ℂ [×2]→L[ℝ] ℂ), a = 0 → b = 0 → c = 0 →
        graphDbarJet Φ Jt Γ₀ z a ((cylWeight Γ₀ z)⁻¹ • b) (((cylWeight Γ₀ z)⁻¹) ^ 2 • c) = 0 := by
      rintro a b c rfl rfl rfl
      have e1 : (cylWeight Γ₀ z)⁻¹ • (0 : ℂ [×1]→L[ℝ] ℂ) = 0 := by ext; simp
      have e2 : ((cylWeight Γ₀ z)⁻¹) ^ 2 • (0 : ℂ [×2]→L[ℝ] ℂ) = 0 := by ext; simp
      rw [e1, e2]
      exact hjet z h4
    exact key _ _ _ h1 h2 h3
  refine Prod.ext (cylLpOrZero_eq_zero ?_) (cylLpOrZero_eq_zero ?_)
  · filter_upwards [hj] with z hz
    simp only [Pi.zero_apply]
    rw [hz]; rfl
  · filter_upwards [hj] with z hz
    simp only [Pi.zero_apply]
    rw [hz]; rfl

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric

theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΦ : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      DifferentiableAt ℝ Φ (z, 0) ∧ Function.Bijective (fderiv ℝ Φ (z, 0)))
    (hΦ0 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Φ (z, 0) = u₀ z)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      (Jt (u₀ z)).comp (Jt (u₀ z)) = -ContinuousLinearMap.id ℝ (V 1))
    (hu : JHolomorphic.IsJHolomorphicOn Jt (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) u₀) :
    graphDbarMap Φ Jt Γ₀ 0 = 0 :=
  graphDbarMap_zero_of_isJHolomorphicOn_aux Φ Jt Γ₀ u₀ hΦ hΦ0 hJ hu
