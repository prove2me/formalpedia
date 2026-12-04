-- Prove2me | solution 1 for FiniteEnergyPlane.uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T10:51:14.799623+00:00
-- url     : https://prove2.me/submissions/48ec2532-24a5-4ba0-8c24-be028cf60adf

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_65.hex_bf.Thm_JHolomorphic_enorm_sub_le_of_contDiffOn_ball
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Basic



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (ρ : ℝ) (g : ℂ → F)
    (hg : ContDiffOn ℝ 1 g {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hK : eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, UniformContinuousOn g {z : ℂ | ‖z‖ < r ∧ 0 < z.im} := by
  intro r hr
  set D₀ : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} with hD₀
  obtain ⟨C, hC⟩ := JHolomorphic.enorm_sub_le_of_contDiffOn_ball (E := F) p hp
  set K : ℝ := (eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict D₀)).toReal with hKdef
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  set α : ℝ := 1 - 2 / p with hαdef
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_one (by linarith)]; exact hp
  set B : ℝ → ℝ := fun T => max C 0 * T ^ α * K with hBdef
  -- one ball
  have hlink : ∀ (c : ℂ) (R T : ℝ), 0 < R → R ≤ T → ball c R ⊆ D₀ →
      ∀ z ∈ ball c R, ∀ w ∈ ball c R, ‖g z - g w‖ ≤ B T := by
    intro c R T hR hRT hB z hz w hw
    have h := hC c R hR g (hg.mono hB) z hz w hw
    have hmono : eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict (ball c R)) ≤
        ENNReal.ofReal K := by
      rw [hKdef, ENNReal.ofReal_toReal hK.ne]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hB le_rfl)
    have hcoef : C * R ^ (1 - 2 / p) ≤ max C 0 * T ^ α := by
      have h1 : 0 ≤ R ^ α := Real.rpow_nonneg hR.le _
      have h2 : R ^ α ≤ T ^ α := Real.rpow_le_rpow hR.le hRT hα.le
      calc C * R ^ (1 - 2 / p) = C * R ^ α := rfl
        _ ≤ max C 0 * R ^ α := mul_le_mul_of_nonneg_right (le_max_left _ _) h1
        _ ≤ max C 0 * T ^ α := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    have hTnn : 0 ≤ max C 0 * T ^ α :=
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (hR.le.trans hRT) _)
    have h' : ‖g z - g w‖ₑ ≤ ENNReal.ofReal (B T) := by
      calc ‖g z - g w‖ₑ ≤ _ := h
        _ ≤ ENNReal.ofReal (max C 0 * T ^ α) * ENNReal.ofReal K :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) hmono
        _ = ENNReal.ofReal (B T) := by rw [← ENNReal.ofReal_mul hTnn]
    rw [← ofReal_norm] at h'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hTnn hK0)).1 h'
  -- a ball inside `D₀`
  have hball : ∀ (c : ℂ) (R : ℝ), ‖c‖ + R ≤ ρ → R ≤ c.im → ball c R ⊆ D₀ := by
    intro c R h1 h2 v hv
    rw [mem_ball, dist_eq_norm] at hv
    refine ⟨?_, ?_⟩
    · calc ‖v‖ = ‖c + (v - c)‖ := by ring_nf
        _ ≤ ‖c‖ + ‖v - c‖ := norm_add_le _ _
        _ < ρ := by linarith
    · have h3 := Complex.abs_im_le_norm (v - c)
      rw [Complex.sub_im] at h3
      have h4 := neg_abs_le (v.im - c.im)
      linarith
  -- the lift by `η i`
  have hnI : ∀ η : ℝ, 0 < η → ‖(η : ℂ) * Complex.I‖ = η := by
    intro η hη
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have himI : ∀ (z : ℂ) (η : ℝ), (z + (η : ℂ) * Complex.I).im = z.im + η := by
    intro z η; simp
  -- vertical link
  have hvert : ∀ η : ℝ, 0 < η → r + 4 * η ≤ ρ → ∀ z : ℂ, ‖z‖ < r → 0 < z.im →
      ‖g z - g (z + (η : ℂ) * Complex.I)‖ ≤ B (2 * η) := by
    intro η hη hrη z hz hzi
    set a : ℂ := z + (η : ℂ) * Complex.I with ha
    set m : ℝ := min z.im η with hm
    have hm0 : 0 < m := lt_min hzi hη
    have hmη : m ≤ η := min_le_right _ _
    have hmz : m ≤ z.im := min_le_left _ _
    set R : ℝ := η + m / 2 with hR
    have hR0 : 0 < R := by positivity
    have ha_norm : ‖a‖ ≤ ‖z‖ + η := by
      calc ‖a‖ ≤ ‖z‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖z‖ + η := by rw [hnI η hη]
    have hBsub : ball a R ⊆ D₀ := by
      apply hball
      · linarith
      · rw [ha, himI]; linarith
    have hzB : z ∈ ball a R := by
      rw [mem_ball, dist_eq_norm, ha, show z - (z + (η : ℂ) * Complex.I) = -((η : ℂ) * Complex.I)
        by ring, norm_neg, hnI η hη]
      linarith
    have haB : a ∈ ball a R := mem_ball_self hR0
    exact hlink a R (2 * η) hR0 (by linarith) hBsub z hzB a haB
  -- horizontal link
  have hhor : ∀ η : ℝ, 0 < η → r + 4 * η ≤ ρ → ∀ z w : ℂ, ‖z‖ < r → 0 < z.im →
      dist z w < η →
      ‖g (z + (η : ℂ) * Complex.I) - g (w + (η : ℂ) * Complex.I)‖ ≤ B (2 * η) := by
    intro η hη hrη z w hz hzi hzw
    set a : ℂ := z + (η : ℂ) * Complex.I with ha
    have ha_norm : ‖a‖ ≤ ‖z‖ + η := by
      calc ‖a‖ ≤ ‖z‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖z‖ + η := by rw [hnI η hη]
    have hBsub : ball a η ⊆ D₀ := by
      apply hball
      · linarith
      · rw [ha, himI]; linarith
    have hbB : w + (η : ℂ) * Complex.I ∈ ball a η := by
      rw [mem_ball, dist_eq_norm, ha,
        show w + (η : ℂ) * Complex.I - (z + (η : ℂ) * Complex.I) = w - z by ring,
        ← dist_eq_norm, dist_comm]
      exact hzw
    exact hlink a η (2 * η) hη (by linarith) hBsub a (mem_ball_self hη) _ hbB
  -- choose `η`
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hcont : Continuous fun η : ℝ => 3 * B (2 * η) := by
    simp only [hBdef]
    exact continuous_const.mul (((continuous_const.mul
      ((Real.continuous_rpow_const hα.le).comp (continuous_const.mul continuous_id)))).mul
      continuous_const)
  have h0 : 3 * B (2 * 0) = 0 := by
    simp only [hBdef, mul_zero]
    rw [Real.zero_rpow hα.ne']; ring
  have hη₀ : 0 < (ρ - r) / 4 := by linarith
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), 3 * B (2 * η) < ε ∧ η < (ρ - r) / 4 := by
    refine ((hcont.tendsto 0).eventually (gt_mem_nhds ?_)).and (Iio_mem_nhds hη₀)
    rw [h0]; exact hε
  obtain ⟨η, ⟨hηε, hηr⟩, hη0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hη0' : (0 : ℝ) < η := hη0
  have hrη : r + 4 * η ≤ ρ := by linarith
  refine ⟨η, hη0', fun z hz w hw hzw => ?_⟩
  rw [dist_eq_norm]
  have e1 := hvert η hη0' hrη z hz.1 hz.2
  have e2 := hhor η hη0' hrη z w hz.1 hz.2 hzw
  have e3 := hvert η hη0' hrη w hw.1 hw.2
  rw [norm_sub_rev] at e3
  calc ‖g z - g w‖ = ‖(g z - g (z + (η : ℂ) * Complex.I)) +
        (g (z + (η : ℂ) * Complex.I) - g (w + (η : ℂ) * Complex.I)) +
        (g (w + (η : ℂ) * Complex.I) - g w)‖ := by congr 1; abel
    _ ≤ ‖g z - g (z + (η : ℂ) * Complex.I)‖ +
        ‖g (z + (η : ℂ) * Complex.I) - g (w + (η : ℂ) * Complex.I)‖ +
        ‖g (w + (η : ℂ) * Complex.I) - g w‖ := norm_add₃_le
    _ ≤ 3 * B (2 * η) := by linarith
    _ < ε := hηε

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (p : ℝ) (hp : 2 < p) (ρ : ℝ) (g : ℂ → F)
    (hg : ContDiffOn ℝ 1 g {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hK : eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, UniformContinuousOn g {z : ℂ | ‖z‖ < r ∧ 0 < z.im} :=
  uniformContinuousOn_halfDisk_of_eLpNorm_fderiv_lt_top_aux p hp ρ g hg hK
