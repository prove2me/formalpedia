-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_estimate_zpow_zeroOrder
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T23:01:41.471251+00:00
-- url     : https://prove2.me/submissions/2716a24c-cdf2-487a-aac6-cba4ddd47f4e

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_27.hex_02.Thm_FiniteEnergyPlane_disk_riemannHilbert_estimate
import Theorems.hex_cf.hex_4b.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_zpow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem REG_TAN_E_contDiff_ccwLoop : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (ContDiff.cexp (h1.mul (contDiff_const (c := Complex.I))))

theorem REG_TAN_E_ccwLoop_ne (t : ℝ) : ccwLoop 1 t ≠ 0 := by
  simp [ccwLoop, Complex.exp_ne_zero]

theorem REG_TAN_E_contDiff_zpow (k : ℤ) : ContDiff ℝ ∞ (fun t => ccwLoop 1 t ^ k) := by
  rcases k with n | n
  · simpa [zpow_natCast] using REG_TAN_E_contDiff_ccwLoop.pow n
  · simp only [zpow_negSucc]
    exact (REG_TAN_E_contDiff_ccwLoop.pow (n + 1)).inv fun t => pow_ne_zero _ (REG_TAN_E_ccwLoop_ne t)

theorem disk_riemannHilbert_estimate_zpow_zeroOrder_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContinuousOn A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) →
      ∀ g : ℂ → ℂ, AEStronglyMeasurable g (volume.restrict (ball 0 1)) →
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun z => ds w z + Complex.I * dt w z + A z (w z) - g z) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) +
          eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  obtain ⟨C0, hC0⟩ := disk_riemannHilbert_estimate p hp (fun t => ccwLoop 1 t ^ k)
    (REG_TAN_E_contDiff_zpow k) k (hasLoopWind_ccwLoop_zpow k)
  obtain ⟨MA, hMA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hA
  set m : ℝ≥0 := MA.toNNReal with hm
  refine ⟨C0 * (1 + m), fun w hw hbd g hg => ?_⟩
  set μ := volume.restrict (ball (0 : ℂ) 1)
  set P := ENNReal.ofReal p
  have hP : 1 ≤ P := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hwc : ContinuousOn w (ball 0 1) := hw.continuousOn.mono hball
  have hwm : AEStronglyMeasurable w μ := hwc.aestronglyMeasurable measurableSet_ball
  have hdb : AEStronglyMeasurable (fun z => ds w z + Complex.I * dt w z) μ :=
    ((measurable_fderiv_apply_const ℝ w (1 : ℂ)).add
      (measurable_const.mul (measurable_fderiv_apply_const ℝ w Complex.I))).aestronglyMeasurable
  have hAw : AEStronglyMeasurable (fun z => A z (w z)) μ :=
    ((hA.mono hball).clm_apply hwc).aestronglyMeasurable measurableSet_ball
  have hres : AEStronglyMeasurable (fun z => ds w z + Complex.I * dt w z + A z (w z) - g z) μ :=
    (hdb.add hAw).sub hg
  have hAwle : eLpNorm (fun z => A z (w z)) P μ ≤ (m : ℝ≥0∞) * eLpNorm w P μ := by
    have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := μ) (f := fun z => A z (w z))
      (g := w) (c := m) ?_ P
    · exact this.trans_eq (by rw [ENNReal.smul_def, smul_eq_mul])
    refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun z hz => ?_)
    rw [← NNReal.coe_le_coe]
    push_cast
    calc ‖A z (w z)‖ ≤ ‖A z‖ * ‖w z‖ := (A z).le_opNorm _
      _ ≤ MA * ‖w z‖ := by gcongr; exact hMA z (hball hz)
      _ ≤ (m : ℝ) * ‖w z‖ := by gcongr; exact Real.le_coe_toNNReal MA
  have hsplit : (fun z => ds w z + Complex.I * dt w z) =
      (fun z => ds w z + Complex.I * dt w z + A z (w z) - g z) + g - fun z => A z (w z) := by
    funext z; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hdbar : eLpNorm (fun z => ds w z + Complex.I * dt w z) P μ ≤
      eLpNorm (fun z => ds w z + Complex.I * dt w z + A z (w z) - g z) P μ + eLpNorm g P μ +
        (m : ℝ≥0∞) * eLpNorm w P μ := by
    rw [hsplit]
    refine (eLpNorm_sub_le (hres.add hg) hAw hP).trans ?_
    exact add_le_add (eLpNorm_add_le hres hg hP) hAwle
  refine (hC0 w hw hbd).trans ?_
  set R := eLpNorm (fun z => ds w z + Complex.I * dt w z + A z (w z) - g z) P μ
  set G := eLpNorm g P μ
  set Wn := eLpNorm w P μ
  calc (C0 : ℝ≥0∞) * (eLpNorm (fun z => ds w z + Complex.I * dt w z) P μ + Wn)
      ≤ C0 * (R + G + m * Wn + Wn) := by gcongr
    _ ≤ C0 * ((1 + m) * (R + G + Wn)) := by
        gcongr
        calc R + G + m * Wn + Wn = (R + G + Wn) + m * Wn := by ring
          _ ≤ (R + G + Wn) + m * (R + G + Wn) := by gcongr; exact le_add_self
          _ = (1 + m) * (R + G + Wn) := by ring
    _ = ((C0 * (1 + m) : ℝ≥0) : ℝ≥0∞) * (R + G + Wn) := by push_cast; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContinuousOn A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ 1 w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • ccwLoop 1 t ^ k) →
      ∀ g : ℂ → ℂ, AEStronglyMeasurable g (volume.restrict (ball 0 1)) →
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun z => ds w z + Complex.I * dt w z + A z (w z) - g z) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) +
          eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1))) :=
  disk_riemannHilbert_estimate_zpow_zeroOrder_aux A hA k p hp
