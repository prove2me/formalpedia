-- Prove2me | solution 1 for FiniteEnergyPlane.sobolevNorm_two_le_of_dbarJ_chart_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T18:10:39.640512+00:00
-- url     : https://prove2.me/submissions/70be2aeb-884d-4e3d-9f0b-362b34c1931f

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib
import Theorems.hex_67.hex_c8.Thm_DbarRegularity_sobolevNorm_zero
import Theorems.hex_88.hex_c1.Thm_DbarRegularity_sobolevNorm_lt_top
import Theorems.hex_a1.hex_a9.Thm_FiniteEnergyPlane_sobolevNorm_two_le_linearization
import Theorems.hex_f4.hex_3d.Thm_FiniteEnergyPlane_sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem k2a_absorb (S A B : ℝ≥0∞) (hS : S ≠ ⊤) (hA : A ≤ 1 / 2) (h : S ≤ A * S + B) :
    S ≤ 2 * B := by
  by_cases hB : B = ⊤
  · simp [hB]
  have hA' : A ≠ ⊤ := ne_top_of_le_ne_top (by simp) hA
  have hR : A * S + B ≠ ⊤ := by finiteness
  have h' := (ENNReal.toReal_le_toReal hS hR).2 h
  rw [ENNReal.toReal_add (by finiteness) hB, ENNReal.toReal_mul] at h'
  have hA2 : A.toReal ≤ 1 / 2 := by
    have := ENNReal.toReal_mono (by simp) hA
    simpa using this
  have hS0 := ENNReal.toReal_nonneg (a := S)
  have hA0 := ENNReal.toReal_nonneg (a := A)
  have hfin : S.toReal ≤ 2 * B.toReal := by nlinarith
  refine (ENNReal.toReal_le_toReal hS (by finiteness)).1 ?_
  rw [ENNReal.toReal_mul]
  simpa using hfin

theorem k2a_small (c : ℝ≥0) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / (2 * ((c : ℝ) + 1))) :
    (c : ℝ≥0∞) * ENNReal.ofReal s ≤ 1 / 2 := by
  have h2 : (0 : ℝ) < 2 * ((c : ℝ) + 1) := by positivity
  have hr : (c : ℝ) * s ≤ 1 / 2 := by
    calc (c : ℝ) * s ≤ c * (1 / (2 * ((c : ℝ) + 1))) := mul_le_mul_of_nonneg_left hs c.2
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ h2]
        nlinarith [c.2]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
  calc ENNReal.ofReal ((c : ℝ) * s) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hr
    _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos two_pos]; simp

theorem sobolevNorm_two_le_of_dbarJ_chart_eq_zero_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (ρ₁ : ℝ) (K : ℝ≥0), 0 < ρ₁ ∧ ∀ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) → ∀ s : ℝ, s ≤ ρ₁ →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ ≤ s) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ ξ z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤ K * ENNReal.ofReal s := by
  obtain ⟨ρD, KD, hρD, hD⟩ := sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero H hH e ρ
    he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ hΦ0 p hp hp'
  obtain ⟨CE, hE⟩ := sobolevNorm_two_le_linearization H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ p hp
    hp'
  set Vp : ℝ≥0∞ := volume (ball (0 : ℂ) 1) ^ p.toReal⁻¹ with hVp
  have hVpt : Vp ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) measure_ball_lt_top.ne
  refine ⟨min ρD (1 / (2 * (((CE * KD : ℝ≥0) : ℝ) + 1))), 2 * CE * Vp.toNNReal,
    lt_min hρD (by positivity), ?_⟩
  intro ξ hξ hbc s hs hsup hdsup hhol
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hsup 0 (by simp))
  -- `Φ (·, 0) = u₀` is holomorphic
  have hhol0 : ∀ z ∈ ball (0 : ℂ) 1,
      JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, (0 : ℂ → V 1) w)) z = 0 := by
    intro z hz
    have heq : (fun w => Φ (w, (0 : ℂ → V 1) w)) =ᶠ[𝓝 z] u₀ := by
      filter_upwards [closedBall_mem_nhds_of_mem hz] with w hw
      exact (hΦ0 w hw).1
    have hhol : JHolomorphic.dbarJ (Jtilde H J₀) u₀ z = 0 :=
      (hu₀.1.2.2.2.1 z ⟨hz, by simp⟩).2
    rw [← hhol]
    simp only [JHolomorphic.dbarJ, heq.fderiv_eq, heq.eq_of_nhds]
  have hdiff := hD 0 ξ contDiffOn_const hξ s (min_le_left _ _ |>.trans' hs)
    (fun z hz => ⟨by simpa using hs0, hsup z hz⟩)
    (fun z hz => ⟨by simpa using hs0, hdsup z hz⟩) hhol0 hhol
  have hz2 : DbarRegularity.sobolevNorm 2 p (ball 0 1) (0 : ℂ → V 1) = 0 :=
    DbarRegularity.sobolevNorm_zero 2 p _
  simp only [sub_zero, hz2, add_zero] at hdiff
  have hEξ := hE ξ _ hξ hbc (fun z _ => rfl)
  set S := DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ with hS
  have hSt : S ≠ ⊤ := (DbarRegularity.sobolevNorm_lt_top 2 p 0 1 one_pos ξ
    (hξ.of_le ENat.LEInfty.out)).ne
  have hP : eLpNorm ξ p (volume.restrict (ball 0 1)) ≤ Vp * ENNReal.ofReal s := by
    have h := eLpNorm_le_of_ae_bound (μ := volume.restrict (ball (0 : ℂ) 1)) (p := p) (f := ξ)
      (C := s) (ae_restrict_of_forall_mem (μ := volume) measurableSet_ball
        fun z hz => hsup z (ball_subset_closedBall hz))
    rwa [Measure.restrict_apply_univ] at h
  have hsmall : ((CE : ℝ≥0∞) * KD) * ENNReal.ofReal s ≤ 1 / 2 := by
    have := k2a_small (CE * KD) s hs0 (hs.trans (min_le_right _ _))
    simpa using this
  have hmain : S ≤ ((CE : ℝ≥0∞) * KD * ENNReal.ofReal s) * S +
      CE * eLpNorm ξ p (volume.restrict (ball 0 1)) := by
    calc S ≤ CE * (DbarRegularity.sobolevNorm 1 p (ball 0 1)
            (fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0) +
          eLpNorm ξ p (volume.restrict (ball 0 1))) := hEξ
      _ ≤ CE * (KD * ENNReal.ofReal s * S + eLpNorm ξ p (volume.restrict (ball 0 1))) := by
          gcongr
      _ = _ := by ring
  have habs := k2a_absorb S _ _ hSt hsmall hmain
  calc S ≤ 2 * (CE * eLpNorm ξ p (volume.restrict (ball 0 1))) := habs
    _ ≤ 2 * (CE * (Vp * ENNReal.ofReal s)) := by gcongr
    _ = ((2 * CE * Vp.toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal s := by
        push_cast [ENNReal.coe_toNNReal hVpt]
        ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (ρ₁ : ℝ) (K : ℝ≥0), 0 < ρ₁ ∧ ∀ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) → ∀ s : ℝ, s ≤ ρ₁ →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ ≤ s) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ ξ z‖ ≤ s) →
      (∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, ξ w)) z = 0) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤ K * ENNReal.ofReal s :=
  sobolevNorm_two_le_of_dbarJ_chart_eq_zero_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ hΦ0 p hp hp'
