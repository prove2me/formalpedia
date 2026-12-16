-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyFluxSourceTrajectory_deriv_time_holder_positive_window
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:33:55.311635+00:00
-- url     : https://prove2.me/submissions/5b056910-7d16-486c-97bd-3fdd6548647e

import Definitions.hex_be.hex_1a.Def_Chemotaxis_Paper1_WholeLineCauchyC2Bootstrap
import Mathlib
import Theorems.hex_30.hex_92.Thm_Chemotaxis_Paper1_exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
 theorem sqrt_sqrt_rpow_eq_quarter_rpow
    {d rho : ℝ} (hd : 0 ≤ d) :
    (Real.sqrt (Real.sqrt d)) ^ rho = d ^ (rho / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hd, ← Real.rpow_mul hd]
  congr 1
  ring
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) {M T a b theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ alpha C : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ C ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |deriv
              (wholeLineCauchyFluxSourceTrajectory p hM hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1 x -
            deriv
              (wholeLineCauchyFluxSourceTrajectory p hM hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1 x| ≤
          C * |t - s| ^ alpha := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let F : ℝ → WholeLineBUC :=
    wholeLineCauchyFluxSourceTrajectory p hM hT U
  have hstripWindow : ∀ q ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT U q).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro q hq x
    have hq0 : 0 ≤ q := ha.le.trans hq.1
    have hqT : q ≤ T := hq.2.trans hbT
    let zq : Set.Icc (0 : ℝ) T := ⟨q, hq0, hqT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U q = U zq :=
      wholeLineBUCTrajectoryExtend_eq hT U zq.2
    rw [hext]
    exact hstrip zq x
  rcases
      exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
        p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          heta0 heta1 hrel hstrip with
    ⟨Hu, hHu, hutime⟩
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_holder_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        heta0 heta1 hrel hstripWindow with
    ⟨rho, K, hrho0, hrho1, hK, hFholder⟩
  let L : ℝ := wholeLineCauchyFluxLip p M
  have hL : 0 ≤ L := wholeLineCauchyFluxLip_nonneg p hM
  let alpha : ℝ := rho / 4
  have halpha0 : 0 < alpha := by dsimp [alpha]; positivity
  have halpha1 : alpha ≤ 1 := by dsimp [alpha]; linarith
  let C : ℝ := 2 * K + 2 * (L * Hu)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨alpha, C, halpha0, halpha1, hC, ?_⟩
  intro s hs t ht x hdist
  by_cases hts : t = s
  · subst t
    simp [Real.zero_rpow halpha0.ne']
  let d : ℝ := |t - s|
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdpos : 0 < d := by
    dsimp [d]
    exact abs_pos.mpr (sub_ne_zero.mpr hts)
  have hd1 : d ≤ 1 := by simpa [d] using hdist
  let r : ℝ := Real.sqrt (Real.sqrt d)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hsqrt1 : Real.sqrt d ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hd1
  have hr1 : r ≤ 1 := by
    dsimp [r]
    simpa using Real.sqrt_le_sqrt hsqrt1
  have hrr : r * r = Real.sqrt d := by
    dsimp [r]
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg d)]
  have hrpow : r ≤ r ^ rho := by
    have hp := Real.rpow_le_rpow_of_exponent_ge'
      hr0 hr1 hrho0.le hrho1.le
    simpa using hp
  have hFdist : dist (F t) (F s) ≤ L * Hu * Real.sqrt d := by
    calc
      dist (F t) (F s) ≤ L *
          dist (wholeLineBUCTrajectoryExtend hT U t)
            (wholeLineBUCTrajectoryExtend hT U s) := by
              simpa [F, L, wholeLineCauchyFluxSourceTrajectory] using
                (wholeLineCauchyTruncatedFluxBUC_dist_le p hM
                  (wholeLineBUCTrajectoryExtend hT U t)
                  (wholeLineBUCTrajectoryExtend hT U s))
      _ ≤ L * (Hu * |t - s| ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hutime s hs t ht hdist) hL
      _ = L * Hu * Real.sqrt d := by
        simp only [d, Real.sqrt_eq_rpow]
        ring
  have hval : ∀ y, |(F t).1 y - (F s).1 y| ≤
      L * Hu * Real.sqrt d := by
    intro y
    exact (WholeLineBUC.pointwise_abs_sub_le_dist (F t) (F s) y).trans hFdist
  have htpos : 0 < t := ha.trans_le ht.1
  have hspos : 0 < s := ha.trans_le hs.1
  let zt : Set.Icc (0 : ℝ) T :=
    ⟨t, htpos.le, ht.2.trans hbT⟩
  let zs : Set.Icc (0 : ℝ) T :=
    ⟨s, hspos.le, hs.2.trans hbT⟩
  have hFt : ∀ y, HasDerivAt (F t).1 (deriv (F t).1 y) y := by
    intro y
    have hsp :=
      (wholeLineCauchyFluxSourceTrajectory_slice_hasDerivAt_positive
        p hM hT u₀ hsmall zt htpos (hstrip zt) y).differentiableAt.hasDerivAt
    simpa [F, U] using hsp
  have hFs : ∀ y, HasDerivAt (F s).1 (deriv (F s).1 y) y := by
    intro y
    have hsp :=
      (wholeLineCauchyFluxSourceTrajectory_slice_hasDerivAt_positive
        p hM hT u₀ hsmall zs hspos (hstrip zs) y).differentiableAt.hasDerivAt
    simpa [F, U] using hsp
  have hinterp := deriv_sub_abs_le_of_common_holder
    hK hrho0 hrpos hFt hFs
      (by simpa [F, U] using hFholder t ht)
      (by simpa [F, U] using hFholder s hs)
      hval x
  have hdiv : (L * Hu * Real.sqrt d) / r = L * Hu * r := by
    rw [← hrr]
    field_simp
  calc
    |deriv
          (wholeLineCauchyFluxSourceTrajectory p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1 x -
        deriv
          (wholeLineCauchyFluxSourceTrajectory p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1 x| =
        |deriv (F t).1 x - deriv (F s).1 x| := by rfl
    _ ≤ 2 * K * r ^ rho + 2 * (L * Hu * Real.sqrt d) / r := hinterp
    _ = 2 * K * r ^ rho + 2 * ((L * Hu * Real.sqrt d) / r) := by ring
    _ = 2 * K * r ^ rho + 2 * (L * Hu) * r := by rw [hdiv]; ring
    _ ≤ 2 * K * r ^ rho + 2 * (L * Hu) * r ^ rho := by gcongr
    _ = C * d ^ alpha := by
      rw [show r ^ rho = d ^ (rho / 4) from
        sqrt_sqrt_rpow_eq_quarter_rpow hd0]
      dsimp [C, alpha]
      ring
    _ = C * |t - s| ^ alpha := by rfl
