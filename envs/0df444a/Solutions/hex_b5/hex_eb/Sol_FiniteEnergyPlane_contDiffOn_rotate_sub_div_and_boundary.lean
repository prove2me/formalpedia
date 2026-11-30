-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_rotate_sub_div_and_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T22:06:12.139138+00:00
-- url     : https://prove2.me/submissions/e7e94205-2146-435b-93b7-38e547042dac

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem REG_TAN_B_rot_ccwLoop (α t : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) * ccwLoop 1 t = ccwLoop 1 (t + α / (2 * π)) := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [← Complex.exp_add]
  congr 1
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem contDiffOn_rotate_sub_div_and_boundary_aux (k : ℤ) (α : ℝ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (hbd : ∀ t, ∃ s : ℝ, w (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) :
    ContDiffOn ℝ ∞ (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (closedBall 0 1) ∧
      ∀ t, ∃ s : ℝ, (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * ccwLoop 1 t) - w (ccwLoop 1 t)) / (α : ℂ) =
          s • ccwLoop 1 t ^ k := by
  constructor
  · have hmap : Set.MapsTo (fun z : ℂ => Complex.exp ((α : ℂ) * Complex.I) * z)
        (closedBall 0 1) (closedBall 0 1) := by
      intro z hz
      simpa [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I] using hz
    have hc : ContDiffOn ℝ ∞ (fun z : ℂ => w (Complex.exp ((α : ℂ) * Complex.I) * z))
        (closedBall 0 1) :=
      hw.comp (contDiff_const.mul contDiff_id).contDiffOn hmap
    exact ((contDiffOn_const.mul hc).sub hw).div_const _
  · intro t
    obtain ⟨s1, hs1⟩ := hbd (t + α / (2 * π))
    obtain ⟨s0, hs0⟩ := hbd t
    refine ⟨(s1 - s0) / α, ?_⟩
    rw [REG_TAN_B_rot_ccwLoop, hs1, hs0, ← REG_TAN_B_rot_ccwLoop, mul_zpow,
      ← Complex.exp_int_mul]
    simp only [Complex.real_smul]
    have he : Complex.exp (-((k : ℂ) * α) * Complex.I) * Complex.exp ((k : ℂ) * ((α : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    push_cast
    linear_combination (↑s1 * ccwLoop 1 t ^ k / (α : ℂ)) * he

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (k : ℤ) (α : ℝ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (hbd : ∀ t, ∃ s : ℝ, w (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) :
    ContDiffOn ℝ ∞ (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (closedBall 0 1) ∧
      ∀ t, ∃ s : ℝ, (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * ccwLoop 1 t) - w (ccwLoop 1 t)) / (α : ℂ) =
          s • ccwLoop 1 t ^ k :=
  contDiffOn_rotate_sub_div_and_boundary_aux k α w hw hbd
