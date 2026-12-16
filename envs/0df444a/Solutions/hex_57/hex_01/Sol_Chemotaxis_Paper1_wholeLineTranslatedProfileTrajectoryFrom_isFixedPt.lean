-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineTranslatedProfileTrajectoryFrom_isFixedPt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:31:22.710761+00:00
-- url     : https://prove2.me/submissions/fba4f2b2-41d5-42fb-8efc-cdd053058a8c

import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Definitions.hex_0d.hex_2e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveTrajectory
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenElliptic_deriv_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    deriv (frozenElliptic p (fun y => U (y + a))) x =
      deriv (frozenElliptic p U) (x + a) := by
  rw [frozenElliptic_comp_add_const_fun p hU hU0 a]
  exact deriv_comp_add_const (frozenElliptic p U) a x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Arbitrary spatial translation version of the same heat-convolution
identity. -/
theorem wholeLineCauchyHeatOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatOp t f (x + d) =
      wholeLineCauchyHeatOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
  congr 1
  let g : ℝ → ℝ := fun y => heatKernel t (x + d - y) * f y
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, heatKernel t (x + d - y) * f y) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  congr 2
  ring
/-- Arbitrary spatial translation also commutes with the kernel-gradient
operator. -/
theorem wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatGradOp t f (x + d) =
      wholeLineCauchyHeatGradOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatGradOp
  let g : ℝ → ℝ := fun y => Real.exp (-t) *
    (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, Real.exp (-t) *
      (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  rw [deriv_heatKernel_translated_left_global,
    deriv_heatKernel_translated_left_global]
  congr 2
  ring_nf
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem wholeLineTranslatedProfileTrajectoryFrom_apply
    {T : ℝ} (hT : 0 ≤ T)
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (M : ℝ) (hUM : ∀ x, |U x| ≤ M) (c a : ℝ)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M hUM c a z).1 x =
      U (x - c * (a + z.1)) :=
  rfl
theorem wholeLineCauchyFluxSourceTrajectory_translatedProfile
    (p : CMParams) {M T s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (hUIcc : ∀ x, U x ∈ Set.Icc (0 : ℝ) M) (c a x : ℝ) :
    (wholeLineCauchyFluxSourceTrajectory p hM hT
      (wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M
        (fun y => by rw [abs_of_nonneg (hUIcc y).1]; exact (hUIcc y).2)
        c a) s).1 x =
      wholeLineChemotaxisFlux p U (x - c * (a + s)) := by
  let hUM : ∀ y, |U y| ≤ M := fun y => by
    rw [abs_of_nonneg (hUIcc y).1]
    exact (hUIcc y).2
  let W := wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M hUM c a
  have hext : wholeLineBUCTrajectoryExtend hT W s = W ⟨s, hs⟩ :=
    wholeLineBUCTrajectoryExtend_eq hT W hs
  rw [wholeLineCauchyFluxSourceTrajectory, hext,
    wholeLineCauchyTruncatedFluxBUC_apply]
  change wholeLineCauchyTruncatedFlux p M
      (fun y => U (y - c * (a + s))) x = _
  have hprofileIcc : ∀ y, U (y - c * (a + s)) ∈ Set.Icc (0 : ℝ) M :=
    fun y => hUIcc _
  rw [congrFun (wholeLineCauchyTruncatedFlux_eq_of_mem_Icc
    p hM hprofileIcc) x]
  unfold wholeLineChemotaxisFlux
  have hUcb : IsCUnifBdd U :=
    WholeLineBUC.isCUnifBdd
      (wholeLineBUCOfUniformBound U hUunif M hUM)
  have hUnn : ∀ y, 0 ≤ U y := fun y => (hUIcc y).1
  have hshiftfun : (fun y => U (y - c * (a + s))) =
      fun y => U (y + (-c * (a + s))) := by
    funext y
    congr 1
    ring
  have hxshift : x - c * (a + s) = x + (-c * (a + s)) := by ring
  rw [hshiftfun, hxshift]
  rw [frozenElliptic_deriv_comp_add_const p hUcb hUnn
    (-c * (a + s)) x]
theorem wholeLineCauchyReactionSourceTrajectory_translatedProfile
    (p : CMParams) {M T s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (hUIcc : ∀ x, U x ∈ Set.Icc (0 : ℝ) M) (c a x : ℝ) :
    (wholeLineCauchyReactionSourceTrajectory p hM hT
      (wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M
        (fun y => by rw [abs_of_nonneg (hUIcc y).1]; exact (hUIcc y).2)
        c a) s).1 x =
      wholeLineCauchyShiftedReaction p U (x - c * (a + s)) := by
  let hUM : ∀ y, |U y| ≤ M := fun y => by
    rw [abs_of_nonneg (hUIcc y).1]
    exact (hUIcc y).2
  let W := wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M hUM c a
  have hext : wholeLineBUCTrajectoryExtend hT W s = W ⟨s, hs⟩ :=
    wholeLineBUCTrajectoryExtend_eq hT W hs
  rw [wholeLineCauchyReactionSourceTrajectory, hext,
    wholeLineCauchyTruncatedReactionBUC_apply]
  change wholeLineCauchyTruncatedReaction p M
      (fun y => U (y - c * (a + s))) x = _
  have hprofileIcc : ∀ y, U (y - c * (a + s)) ∈ Set.Icc (0 : ℝ) M :=
    fun y => hUIcc _
  rw [congrFun (wholeLineCauchyTruncatedReaction_eq_of_mem_Icc
    p hM hprofileIcc) x]
  rfl
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : ℝ → ℝ) (hUunif : UniformContinuous U)
    (hUIcc : ∀ x, U x ∈ Set.Icc (0 : ℝ) M) (c a : ℝ)
    (hstationary : ∀ {t : ℝ}, 0 < t → ∀ x,
      U x = movingFrameHeatOp c t U x +
        (-p.χ) * (∫ r in (0 : ℝ)..t,
          movingFrameHeatGradOp c r
            (wholeLineChemotaxisFlux p U) x) +
        ∫ r in (0 : ℝ)..t,
          movingFrameHeatOp c r
            (wholeLineCauchyShiftedReaction p U) x) :
    let hUM : ∀ x, |U x| ≤ M := fun x => by
      rw [abs_of_nonneg (hUIcc x).1]
      exact (hUIcc x).2
    let u₀ := wholeLineTranslatedProfileBUC U hUunif M hUM c a
    let W := wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M hUM c a
    IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀) W := by
  dsimp only
  let hUM : ∀ x, |U x| ≤ M := fun x => by
    rw [abs_of_nonneg (hUIcc x).1]
    exact (hUIcc x).2
  let u₀ := wholeLineTranslatedProfileBUC U hUunif M hUM c a
  let W := wholeLineTranslatedProfileTrajectoryFrom hT U hUunif M hUM c a
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  let r : ℝ := z.1
  by_cases hr0 : r = 0
  · subst r
    have hz0 : z = ⟨0, ⟨le_rfl, hT⟩⟩ := Subtype.ext hr0
    subst z
    simp [wholeLineCauchyBUCMildMap, wholeLineCauchyGradientDuhamelBUC,
      wholeLineCauchyValueDuhamelBUC]
  have hr : 0 < r := lt_of_le_of_ne z.2.1 (Ne.symm hr0)
  let x₀ : ℝ := x - c * (a + r)
  have hGint := wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
    p hM hT W hr.le
  have hRint := wholeLineCauchyValueBUCIntegrand_intervalIntegrable
    p hM hT W hr.le
  have hhom :
      (wholeLineCauchyHeatBUCTotal r u₀).1 x =
        movingFrameHeatOp c r U x₀ := by
    have htotal : wholeLineCauchyHeatBUCTotal r u₀ =
        wholeLineCauchyHeatBUC r hr u₀ := by
      simp [wholeLineCauchyHeatBUCTotal, hr]
    rw [htotal, wholeLineCauchyHeatBUC_apply]
    unfold movingFrameHeatOp
    have hshift := wholeLineCauchyHeatOp_eval_shift_eq_input_shift
      r (-c * a) U x
    have hinput : (fun y => U (y - c * a)) =
        fun y => U (y + (-c * a)) := by
      funext y
      congr 1
      ring
    change wholeLineCauchyHeatOp r (fun y => U (y - c * a)) x =
      wholeLineCauchyHeatOp r U (x₀ + c * r)
    rw [hinput, ← hshift]
    rw [show x + -c * a = x₀ + c * r by
      dsimp only [x₀, r]
      ring]
  have hGpoint : ∀ s ∈ Set.Ico (0 : ℝ) r,
      (wholeLineCauchyGradientBUCIntegrand p hM hT W r s).1 x =
        movingFrameHeatGradOp c (r - s)
          (wholeLineChemotaxisFlux p U) x₀ := by
    intro s hs
    have hlag : 0 < r - s := sub_pos.mpr hs.2
    have hsT : s ∈ Set.Icc (0 : ℝ) T :=
      ⟨hs.1, hs.2.le.trans z.2.2⟩
    unfold wholeLineCauchyGradientBUCIntegrand
    have htotal : wholeLineCauchyHeatGradientBUCTotal (r - s)
          (wholeLineCauchyFluxSourceTrajectory p hM hT W s) =
        wholeLineCauchyHeatGradientBUC (r - s) hlag
          (wholeLineCauchyFluxSourceTrajectory p hM hT W s) := by
      simp [wholeLineCauchyHeatGradientBUCTotal, hlag]
    rw [htotal, wholeLineCauchyHeatGradientBUC_apply]
    unfold movingFrameHeatGradOp
    have hshift := wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
      (r - s) (-c * (a + s)) (wholeLineChemotaxisFlux p U) x
    have hsrc :
        (wholeLineCauchyFluxSourceTrajectory p hM hT W s).1 =
          fun y => wholeLineChemotaxisFlux p U (y + (-c * (a + s))) := by
      funext y
      rw [wholeLineCauchyFluxSourceTrajectory_translatedProfile
        p hM hT hsT U hUunif hUIcc c a y]
      congr 2
      ring
    rw [hsrc, ← hshift]
    rw [show x₀ + c * (r - s) = x - c * (a + s) by
      dsimp only [x₀, r]
      ring]
    rw [show x + -c * (a + s) = x - c * (a + s) by ring]
  have hRpoint : ∀ s ∈ Set.Ico (0 : ℝ) r,
      (wholeLineCauchyValueBUCIntegrand p hM hT W r s).1 x =
        movingFrameHeatOp c (r - s)
          (wholeLineCauchyShiftedReaction p U) x₀ := by
    intro s hs
    have hlag : 0 < r - s := sub_pos.mpr hs.2
    have hsT : s ∈ Set.Icc (0 : ℝ) T :=
      ⟨hs.1, hs.2.le.trans z.2.2⟩
    unfold wholeLineCauchyValueBUCIntegrand
    have htotal : wholeLineCauchyHeatBUCTotal (r - s)
          (wholeLineCauchyReactionSourceTrajectory p hM hT W s) =
        wholeLineCauchyHeatBUC (r - s) hlag
          (wholeLineCauchyReactionSourceTrajectory p hM hT W s) := by
      simp [wholeLineCauchyHeatBUCTotal, hlag]
    rw [htotal, wholeLineCauchyHeatBUC_apply]
    unfold movingFrameHeatOp
    have hshift := wholeLineCauchyHeatOp_eval_shift_eq_input_shift
      (r - s) (-c * (a + s)) (wholeLineCauchyShiftedReaction p U) x
    have hsrc :
        (wholeLineCauchyReactionSourceTrajectory p hM hT W s).1 =
          fun y => wholeLineCauchyShiftedReaction p U
            (y + (-c * (a + s))) := by
      funext y
      rw [wholeLineCauchyReactionSourceTrajectory_translatedProfile
        p hM hT hsT U hUunif hUIcc c a y]
      congr 2
      ring
    rw [hsrc, ← hshift]
    rw [show x₀ + c * (r - s) = x - c * (a + s) by
      dsimp only [x₀, r]
      ring]
    rw [show x + -c * (a + s) = x - c * (a + s) by ring]
  let G : ℝ → ℝ := fun q => movingFrameHeatGradOp c q
    (wholeLineChemotaxisFlux p U) x₀
  let Q : ℝ → ℝ := fun q => movingFrameHeatOp c q
    (wholeLineCauchyShiftedReaction p U) x₀
  have hGchange :
      (∫ s in (0 : ℝ)..r,
          (wholeLineCauchyGradientBUCIntegrand p hM hT W r s).1 x) =
        ∫ q in (0 : ℝ)..r, G q := by
    calc
      _ = ∫ s in (0 : ℝ)..r, G (r - s) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume r] with s hne hs
        rw [Set.uIoc_of_le hr.le] at hs
        exact hGpoint s ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩
      _ = _ := by
        simp
  have hRchange :
      (∫ s in (0 : ℝ)..r,
          (wholeLineCauchyValueBUCIntegrand p hM hT W r s).1 x) =
        ∫ q in (0 : ℝ)..r, Q q := by
    calc
      _ = ∫ s in (0 : ℝ)..r, Q (r - s) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [Measure.ae_ne volume r] with s hne hs
        rw [Set.uIoc_of_le hr.le] at hs
        exact hRpoint s ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩
      _ = _ := by
        simp
  have hstat := hstationary hr x₀
  change
    (wholeLineCauchyHeatBUCTotal r u₀ +
      (-p.χ) • wholeLineCauchyGradientDuhamelBUC p hM hT W r +
      wholeLineCauchyValueDuhamelBUC p hM hT W r).1 x =
    (W z).1 x
  change (wholeLineCauchyHeatBUCTotal r u₀).1 x +
      (-p.χ) * (wholeLineCauchyGradientDuhamelBUC p hM hT W r).1 x +
      (wholeLineCauchyValueDuhamelBUC p hM hT W r).1 x = U x₀
  rw [wholeLineCauchyGradientDuhamelBUC_apply p hM hT W hr.le x,
    wholeLineCauchyValueDuhamelBUC_apply p hM hT W hr.le x,
    hhom, hGchange, hRchange]
  dsimp only [G, Q] at hstat ⊢
  exact hstat.symm
