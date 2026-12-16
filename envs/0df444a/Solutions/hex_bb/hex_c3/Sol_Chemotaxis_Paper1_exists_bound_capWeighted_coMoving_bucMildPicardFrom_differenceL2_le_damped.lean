-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:15:52.835574+00:00
-- url     : https://prove2.me/submissions/03cce070-c9dc-4c7f-b85f-87d1326dfd99

import Definitions.hex_11.hex_ba.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityActualL2History
import Definitions.hex_68.hex_07.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDampedH0
import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Definitions.hex_b6.hex_47.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPicard
import Mathlib
import Theorems.hex_d0.hex_86.Thm_Chemotaxis_Paper1_exists_capWeighted_coMoving_bucMildMap_differenceL2_of_variable_cap_history

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap is increasing in its spatial argument when `eta` is nonnegative. -/
theorem capWeight_monotone_space {eta : ℝ} (heta : 0 ≤ eta) (R : ℝ) :
    Monotone (capWeight eta R) := by
  apply monotone_of_deriv_nonneg
  · intro z
    exact (capWeight_hasDerivAt eta R z).differentiableAt
  · intro z
    rw [capWeight_deriv_eq]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) heta)
        (capWeight_pos eta R z).le)
      (by positivity)
/-- Uniform logarithmic-Lipschitz estimate for the logistic cap. -/
theorem capWeight_le_exp_abs_mul
    {eta : ℝ} (heta : 0 ≤ eta) (R x y : ℝ) :
    capWeight eta R x ≤
      Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
  rcases le_total x y with hxy | hyx
  · have hmono : capWeight eta R x ≤ capWeight eta R y :=
      capWeight_monotone_space heta R hxy
    have hexp : 1 ≤ Real.exp (2 * eta * |x - y|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _))
    calc
      capWeight eta R x ≤ capWeight eta R y := hmono
      _ ≤ Real.exp (2 * eta * |x - y|) * capWeight eta R y := by
        nlinarith [capWeight_pos eta R y]
  · have hden :
        1 + Real.exp (2 * eta * (y - R)) ≤
          1 + Real.exp (2 * eta * (x - R)) := by
      gcongr
    have hdiv :
        Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (x - R))) ≤
          Real.exp (2 * eta * x) /
            (1 + Real.exp (2 * eta * (y - R))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _)
        (by positivity) hden
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    unfold capWeight
    calc
      Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (x - R))) ≤
        Real.exp (2 * eta * x) /
          (1 + Real.exp (2 * eta * (y - R))) := hdiv
      _ = Real.exp (2 * eta * (x - y)) *
          (Real.exp (2 * eta * y) /
            (1 + Real.exp (2 * eta * (y - R)))) := by
        rw [show Real.exp (2 * eta * x) =
            Real.exp (2 * eta * (x - y)) * Real.exp (2 * eta * y) by
          rw [← Real.exp_add]
          congr 1
          ring]
        ring
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem capMildKernelConstant_nonneg
    (p : CMParams) {M eta T : ℝ} (hM : 0 ≤ M)
    (heta : 0 ≤ eta) (hT : 0 ≤ T) (c : ℝ) :
    0 ≤ capMildKernelConstant p M eta c T := by
  have _ := hT
  unfold capMildKernelConstant capMildGrowthBound
  have hreact : 0 ≤ reactionLip p.α M := reactionLip_nonneg p.hα hM
  positivity
theorem capMildKernelInvSqrtConstant_nonneg
    (p : CMParams) {M eta T : ℝ} (_hM : 0 ≤ M)
    (_heta : 0 ≤ eta) (_hT : 0 ≤ T) (c : ℝ) :
    0 ≤ capMildKernelInvSqrtConstant p M eta c T := by
  unfold capMildKernelInvSqrtConstant capMildGrowthBound
  positivity
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyBUCMildPicardFrom_succ
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (W : WholeLineBUCTrajectory T) (n : ℕ) :
    wholeLineCauchyBUCMildPicardFrom p hM hT u₀ W (n + 1) =
      wholeLineCauchyBUCMildMap p hM hT u₀
        (wholeLineCauchyBUCMildPicardFrom p hM hT u₀ W n) := by
  simp [wholeLineCauchyBUCMildPicardFrom, Function.iterate_succ_apply']
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Shifting an exact cap-weighted `L²` profile costs only the uniform
exponential ratio factor.  This estimate is independent of the cap radius. -/
theorem capWeight_shift_sq_integrable_and_integral_le
    {eta R d : ℝ} (heta : 0 ≤ eta) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hint : Integrable (fun x : ℝ =>
      capWeight eta R x * |f x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |f (x + d)| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) ≤
        Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
  let base : ℝ → ℝ := fun x => capWeight eta R x * |f x| ^ 2
  let shiftedWeight : ℝ → ℝ := fun y =>
    capWeight eta R (y - d) * |f y| ^ 2
  let major : ℝ → ℝ := fun y =>
    Real.exp (2 * eta * |d|) * base y
  have hpoint : ∀ y, shiftedWeight y ≤ major y := by
    intro y
    have hcap := capWeight_le_exp_abs_mul heta R (y - d) y
    have habs : |(y - d) - y| = |d| := by
      rw [show (y - d) - y = -d by ring, abs_neg]
    rw [habs] at hcap
    dsimp only [shiftedWeight, major, base]
    calc
      capWeight eta R (y - d) * |f y| ^ 2 ≤
          (Real.exp (2 * eta * |d|) * capWeight eta R y) *
            |f y| ^ 2 :=
        mul_le_mul_of_nonneg_right hcap (sq_nonneg _)
      _ = Real.exp (2 * eta * |d|) *
          (capWeight eta R y * |f y| ^ 2) := by ring
  have hmajor : Integrable major := by
    simpa only [major, base] using
      hint.const_mul (Real.exp (2 * eta * |d|))
  have hshiftedMeas : AEStronglyMeasurable shiftedWeight volume := by
    dsimp only [shiftedWeight]
    exact (((capWeight_continuous eta R).comp
      (continuous_id.sub continuous_const)).mul
        (hf.abs.pow 2)).aestronglyMeasurable
  have hshifted : Integrable shiftedWeight := by
    refine Integrable.mono' hmajor hshiftedMeas ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (capWeight_pos eta R (y - d)).le (sq_nonneg _))]
      exact hpoint y
  have htarget : Integrable (fun x : ℝ =>
      capWeight eta R x * |f (x + d)| ^ 2) := by
    have hcomp := hshifted.comp_add_right d
    simpa only [shiftedWeight, add_sub_cancel_right] using hcomp
  refine ⟨htarget, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |f (x + d)| ^ 2) =
        ∫ y : ℝ, shiftedWeight y := by
      have htrans := integral_add_right_eq_self (μ := volume) shiftedWeight d
      simpa only [shiftedWeight, add_sub_cancel_right] using htrans
    _ ≤ ∫ y : ℝ, major y := integral_mono hshifted hmajor hpoint
    _ = Real.exp (2 * eta * |d|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by
      rw [integral_const_mul]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- An `L²` representative of a cap-weighted difference recovers both
the raw weighted-square integrability and its scalar energy bound. -/
theorem capEnergy_of_wholeLineRealL2_rep
    {eta R B : ℝ} {d : ℝ → ℝ} (hB : 0 ≤ B)
    (Z : WholeLineRealL2)
    (hrep : ((Z : ℝ → ℝ) =ᵐ[volume]
      fun x => capWeightSqrt eta R x * d x))
    (hZnorm : ‖Z‖ ≤ B) :
    Integrable (fun x : ℝ => capWeight eta R x * |d x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) ≤ B ^ 2 := by
  have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  have hcap : Integrable (fun x : ℝ =>
      (capWeightSqrt eta R x * d x) ^ 2) volume := by
    refine hZsq.congr ?_
    filter_upwards [hrep] with x hx
    rw [hx]
  have hweighted : Integrable (fun x : ℝ =>
      capWeight eta R x * |d x| ^ 2) volume := by
    refine hcap.congr (ae_of_all _ ?_)
    intro x
    exact capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨hweighted, ?_⟩
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  have heq : (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) = ‖Z‖ ^ 2 := by
    rw [← hinner]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      simpa only [pow_two] using
        (capWeightSqrt_mul_sq_eq eta R x (d x)).symm)
  rw [heq]
  exact (sq_le_sq₀ (norm_nonneg Z) hB).2 hZnorm
theorem wholeLineCauchyBUCMildMap_zero_eq_data (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyBUCMildMap p hM hT u₀ U ⟨0, le_rfl, hT⟩ = u₀ := by
  ext x
  simp [wholeLineCauchyBUCMildMap,
    wholeLineCauchyGradientDuhamelBUC,
    wholeLineCauchyValueDuhamelBUC,
    wholeLineCauchyHeatBUCTotal]
theorem wholeLineCauchyBUCMildPicardFrom_zero_eq_data_of_ne_zero (p : CMParams) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (W : WholeLineBUCTrajectory T) :
    ∀ n : ℕ, n ≠ 0 →
      wholeLineCauchyBUCMildPicardFrom p hM hT u₀ W n
          ⟨0, le_rfl, hT⟩ = u₀ := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one,
    wholeLineCauchyBUCMildPicardFrom_succ]
  exact wholeLineCauchyBUCMildMap_zero_eq_data p hM hT u₀ _
theorem wholeLineCauchyBUCMildFixedReference_zero_eq_data (p : CMParams) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀) W) :
    W ⟨0, le_rfl, hT⟩ = u₀ := by
  have h := congrArg
    (fun V : WholeLineBUCTrajectory T => V ⟨0, le_rfl, hT⟩) hfixed
  simpa only [wholeLineCauchyBUCMildMap_zero_eq_data p hM hT u₀ W] using h.symm
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capMildKernelCommonConstant_nonneg
    (p : CMParams) {M eta c T : ℝ}
    (hM : 0 ≤ M) (heta : 0 ≤ eta) (hT : 0 ≤ T) :
    0 ≤ capMildKernelCommonConstant p M eta c T := by
  exact (capMildKernelConstant_nonneg p hM heta hT c).trans
    (le_max_left _ _)
/-- Exponentially growing histories see only the positive-gap Gamma mass of
the elapsed-time cap kernel. -/
theorem intervalIntegral_capKernel_mul_exp_le_dampedMass
    {C0 C1 lambda t : ℝ}
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hlambda : 0 < lambda)
    (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,
        (C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ))) *
          Real.exp (lambda * s)) ≤
      Real.exp (lambda * t) *
        Chemotaxis.PDE.restartedKernelMassPositive
          (max C0 C1) (1 / 2 : ℝ) lambda := by
  have _ := hC1
  let base : ℝ → ℝ := fun r =>
    (C0 + C1 * r ^ (-(1 / 2 : ℝ))) * Real.exp (-lambda * r)
  let major : ℝ → ℝ :=
    Chemotaxis.PDE.restartedSmoothingKernel
      (max C0 C1) (1 / 2 : ℝ) lambda
  have hcommon : 0 ≤ max C0 C1 := hC0.trans (le_max_left _ _)
  have hbaseInt : IntervalIntegrable base volume 0 t := by
    have hpow : IntervalIntegrable
        (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 t :=
      Chemotaxis.PDE.rpow_neg_intervalIntegrable (by norm_num)
    have hkernel : IntervalIntegrable
        (fun r : ℝ => C0 + C1 * r ^ (-(1 / 2 : ℝ))) volume 0 t :=
      intervalIntegrable_const.add (hpow.const_mul C1)
    exact hkernel.mul_continuousOn (by fun_prop)
  have hmajorInt : IntervalIntegrable major volume 0 t := by
    simpa only [major] using
      (Chemotaxis.PDE.restartedSmoothingKernel_intervalIntegrable_positive
        (C := max C0 C1) (theta := (1 / 2 : ℝ))
        (nu := lambda) (T := t) (by norm_num) (by norm_num) hlambda ht)
  have hpoint : ∀ r ∈ Set.Icc (0 : ℝ) t, base r ≤ major r := by
    intro r hr
    have hrpow : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr.1 _
    have hcoef : C0 + C1 * r ^ (-(1 / 2 : ℝ)) ≤
        max C0 C1 * (1 + r ^ (-(1 / 2 : ℝ))) := by
      calc
        C0 + C1 * r ^ (-(1 / 2 : ℝ)) ≤
            max C0 C1 + max C0 C1 * r ^ (-(1 / 2 : ℝ)) :=
          add_le_add (le_max_left _ _)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow)
        _ = max C0 C1 * (1 + r ^ (-(1 / 2 : ℝ))) := by ring
    dsimp only [base, major, Chemotaxis.PDE.restartedSmoothingKernel]
    exact mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
  have hbase_le : (∫ r in (0 : ℝ)..t, base r) ≤
      Chemotaxis.PDE.restartedKernelMassPositive
        (max C0 C1) (1 / 2 : ℝ) lambda := by
    calc
      (∫ r in (0 : ℝ)..t, base r) ≤
          ∫ r in (0 : ℝ)..t, major r :=
        intervalIntegral.integral_mono_on ht hbaseInt hmajorInt hpoint
      _ ≤ Chemotaxis.PDE.restartedKernelMassPositive
          (max C0 C1) (1 / 2 : ℝ) lambda := by
        simpa only [major] using
          (Chemotaxis.PDE.restartedSmoothingKernel_integral_le_positive
            hcommon (by norm_num : 0 < (1 / 2 : ℝ))
              (by norm_num : (1 / 2 : ℝ) < 1) hlambda ht)
  have hrewrite :
      (∫ s in (0 : ℝ)..t,
          (C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ))) *
            Real.exp (lambda * s)) =
        Real.exp (lambda * t) * ∫ r in (0 : ℝ)..t, base r := by
    have hchange :
        (∫ s in (0 : ℝ)..t, base (t - s)) =
          ∫ r in (0 : ℝ)..t, base r := by
      simp
    calc
      (∫ s in (0 : ℝ)..t,
          (C0 + C1 * (t - s) ^ (-(1 / 2 : ℝ))) *
            Real.exp (lambda * s)) =
          ∫ s in (0 : ℝ)..t,
            Real.exp (lambda * t) * base (t - s) := by
        apply intervalIntegral.integral_congr
        intro s _hs
        dsimp only [base]
        rw [show lambda * s = lambda * t + (-lambda * (t - s)) by ring,
          Real.exp_add]
        ring
      _ = Real.exp (lambda * t) *
          ∫ s in (0 : ℝ)..t, base (t - s) := by
        rw [intervalIntegral.integral_const_mul]
      _ = Real.exp (lambda * t) *
          ∫ r in (0 : ℝ)..t, base r := by rw [hchange]
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_left hbase_le (Real.exp_nonneg _)
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) {M T eta R c B₀ lambda : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hlambda : 0 < lambda)
    (hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hdata_meas : Measurable (fun y : ℝ => u₀₂.1 y - u₀₁.1 y))
    (hdata_cap : Integrable (fun y : ℝ => capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2) :
    ∃ B : ℝ,
      B = capMildDampedBallRadius p M T eta c B₀ lambda ∧
      B₀ ≤ B ∧ 0 ≤ B ∧
      ∀ n : ℕ, ∀ z : Set.Icc (0 : ℝ) T,
        ∃ Z : WholeLineRealL2,
          ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
            capWeightSqrt eta R x *
              ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                  (x + c * z.1) -
                (W z).1 (x + c * z.1))) ∧
          ‖Z‖ ≤ B * Real.exp (lambda * z.1) := by
  let C0 : ℝ := capMildKernelConstant p M eta c T
  let C1 : ℝ := capMildKernelInvSqrtConstant p M eta c T
  let C : ℝ := capMildKernelCommonConstant p M eta c T
  let q : ℝ := Chemotaxis.PDE.restartedKernelMassPositive
    C (1 / 2 : ℝ) lambda
  let G : ℝ := capMildGrowthBound eta c T
  let A : ℝ := 2 * G * B₀
  let B : ℝ := A / (1 - q)
  let BT : ℝ := B * Real.exp (lambda * T)
  have hC0 : 0 ≤ C0 := capMildKernelConstant_nonneg p hM heta hT c
  have hC1 : 0 ≤ C1 :=
    capMildKernelInvSqrtConstant_nonneg p hM heta hT c
  have hC : 0 ≤ C := capMildKernelCommonConstant_nonneg p hM heta hT
  have hq0 : 0 ≤ q := by
    dsimp only [q, Chemotaxis.PDE.restartedKernelMassPositive]
    have hgamma : 0 ≤ Real.Gamma (1 - (1 / 2 : ℝ)) :=
      Real.Gamma_nonneg_of_nonneg (by norm_num)
    positivity
  have hd : 0 < 1 - q := sub_pos.mpr hq
  have hG : 1 ≤ G := by
    dsimp only [G, capMildGrowthBound]
    apply Real.one_le_exp
    exact mul_nonneg (by positivity) hT
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact div_nonneg hA hd.le
  have hB₀B : B₀ ≤ B := by
    apply (le_div_iff₀ hd).2
    dsimp only [A, B, G]
    have hqB₀ : 0 ≤ q * B₀ := mul_nonneg hq0 hB₀
    nlinarith
  have hscalar : A + q * B = B := by
    have hdne : 1 - q ≠ 0 := ne_of_gt hd
    dsimp only [B]
    field_simp
    ring
  have hBT : 0 ≤ BT := by
    dsimp only [BT]
    positivity
  refine ⟨B, ?_, hB₀B, hB, ?_⟩
  · rfl
  intro n
  induction n with
  | zero =>
      intro z
      refine ⟨0, ?_, ?_⟩
      · filter_upwards [] with x
        simp [wholeLineCauchyBUCMildPicardFrom]
      · exact (norm_zero.trans_le
          (mul_nonneg hB (Real.exp_nonneg _)))
  | succ n ih =>
      intro z
      by_cases hz0 : z.1 = 0
      · have hz : z = ⟨0, le_rfl, hT⟩ := Subtype.ext hz0
        subst z
        let Zd := wholeLineRealL2OfSqIntegrable
          (fun x : ℝ => capWeightSqrt eta R x *
            (u₀₂.1 x - u₀₁.1 x))
          ((capWeightSqrt_continuous eta R).mul
            (u₀₂.1.continuous.sub u₀₁.1.continuous)).aestronglyMeasurable
          (by
            refine hdata_cap.congr (ae_of_all _ ?_)
            intro x
            exact (capWeightSqrt_mul_sq_eq eta R x
              (u₀₂.1 x - u₀₁.1 x)).symm)
        have hZdrep : ((Zd : ℝ → ℝ) =ᵐ[volume] fun x : ℝ =>
            capWeightSqrt eta R x * (u₀₂.1 x - u₀₁.1 x)) :=
          wholeLineRealL2OfSqIntegrable_coe_ae _ _ _
        have hZdnorm : ‖Zd‖ ≤ B * Real.exp (lambda * (0 : ℝ)) := by
          rw [mul_zero, Real.exp_zero, mul_one]
          apply (sq_le_sq₀ (norm_nonneg Zd) hB).mp
          rw [wholeLineRealL2OfSqIntegrable_norm_sq]
          calc
            (∫ x : ℝ,
                (capWeightSqrt eta R x *
                  (u₀₂.1 x - u₀₁.1 x)) ^ 2) =
                ∫ x : ℝ, capWeight eta R x *
                  |u₀₂.1 x - u₀₁.1 x| ^ 2 := by
              apply integral_congr_ae
              exact ae_of_all _ (fun x =>
                capWeightSqrt_mul_sq_eq eta R x
                  (u₀₂.1 x - u₀₁.1 x))
            _ ≤ B₀ ^ 2 := hdata_energy
            _ ≤ B ^ 2 := (sq_le_sq₀ hB₀ hB).2 hB₀B
        refine ⟨Zd, ?_, hZdnorm⟩
        filter_upwards [hZdrep] with x hx
        simpa only [Nat.succ_eq_add_one,
          wholeLineCauchyBUCMildPicardFrom_succ,
          wholeLineCauchyBUCMildMap_zero_eq_data p hM hT u₀₂,
          wholeLineCauchyBUCMildFixedReference_zero_eq_data p hM hT u₀₁ W hfixed,
          mul_zero, add_zero] using hx
      · have hz : 0 < z.1 := lt_of_le_of_ne z.2.1 (Ne.symm hz0)
        let r : ℝ → ℝ := fun s =>
          if s < 0 then Real.exp (eta * |c * s|) * B₀
          else B * Real.exp (lambda * s)
        have hr : ∀ s, s < z.1 → 0 ≤ r s := by
          intro s _hs
          dsimp only [r]
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le hB₀
          · exact mul_nonneg hB (Real.exp_nonneg _)
        have hr_closed : ∀ s ∈ Set.Icc (0 : ℝ) z.1, 0 ≤ r s := by
          intro s hs
          simp only [r, if_neg (not_lt.mpr hs.1)]
          exact mul_nonneg hB (Real.exp_nonneg _)
        have hr_int : IntervalIntegrable r volume 0 z.1 := by
          have hBexp_cont : Continuous (fun s : ℝ =>
              B * Real.exp (lambda * s)) := by fun_prop
          refine IntervalIntegrable.congr ?_
            (hBexp_cont.intervalIntegrable _ _)
          intro s hs
          rw [Set.uIoc_of_le hz.le] at hs
          simp only [r, if_neg (not_lt.mpr hs.1.le)]
        have hkr_int : IntervalIntegrable
            (fun s : ℝ => (z.1 - s) ^ (-(1 / 2 : ℝ)) * r s)
            volume 0 z.1 := by
          have hBexp_cont : Continuous (fun s : ℝ =>
              B * Real.exp (lambda * s)) := by fun_prop
          refine IntervalIntegrable.congr ?_
            (intervalIntegrable_invSqrt_sub.mul_continuousOn
              hBexp_cont.continuousOn)
          intro s hs
          rw [Set.uIoc_of_le hz.le] at hs
          simp only [r, if_neg (not_lt.mpr hs.1.le)]
        have hrBT : ∀ s ∈ Set.Icc (0 : ℝ) z.1, s < z.1 → r s ≤ BT := by
          intro s hs _hst
          simp only [r, if_neg (not_lt.mpr hs.1)]
          have hsexp : Real.exp (lambda * s) ≤ Real.exp (lambda * T) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left (hs.2.trans z.2.2) hlambda.le
          exact mul_le_mul_of_nonneg_left hsexp hB
        have hclose : ∀ s, s < z.1 → Integrable (fun x => capWeight eta R x *
            |(wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n) s).1
                  (x + c * s) -
              (wholeLineBUCTrajectoryExtend hT W s).1 (x + c * s)| ^ 2) := by
          intro s hs
          by_cases hs0 : s ≤ 0
          · have hextP : wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n) s =
                wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n
                  ⟨0, le_rfl, hT⟩ := by
              unfold wholeLineBUCTrajectoryExtend
              rw [Set.projIcc_of_le_left hT hs0]
            have hextW : wholeLineBUCTrajectoryExtend hT W s =
                W ⟨0, le_rfl, hT⟩ := by
              unfold wholeLineBUCTrajectoryExtend
              rw [Set.projIcc_of_le_left hT hs0]
            by_cases hn0 : n = 0
            · subst n
              simp [hextW, wholeLineCauchyBUCMildPicardFrom]
            · rw [hextP, hextW,
                wholeLineCauchyBUCMildPicardFrom_zero_eq_data_of_ne_zero
                  p hM hT u₀₂ W n hn0,
                wholeLineCauchyBUCMildFixedReference_zero_eq_data
                  p hM hT u₀₁ W hfixed]
              by_cases hsneg : s < 0
              · exact (capWeight_shift_sq_integrable_and_integral_le
                    (d := c * s) heta
                    (u₀₂.1.continuous.sub u₀₁.1.continuous)
                    hdata_cap).1
              · have hs_eq : s = 0 := le_antisymm hs0 (not_lt.mp hsneg)
                subst s
                simpa using hdata_cap
          · have hspos : 0 < s := lt_of_not_ge hs0
            have hsT : s ≤ T := (le_of_lt hs).trans z.2.2
            let zs : Set.Icc (0 : ℝ) T := ⟨s, hspos.le, hsT⟩
            obtain ⟨Zs, hZsrep, hZsnorm⟩ := ih zs
            have hBs : 0 ≤ B * Real.exp (lambda * s) :=
              mul_nonneg hB (Real.exp_nonneg _)
            have hsenergy := capEnergy_of_wholeLineRealL2_rep
              hBs Zs hZsrep hZsnorm
            rw [wholeLineBUCTrajectoryExtend_eq hT _ zs.2,
              wholeLineBUCTrajectoryExtend_eq hT W zs.2]
            simpa only [zs] using hsenergy.1
        have henergy : ∀ s, s < z.1 → (∫ x : ℝ, capWeight eta R x *
            |(wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n) s).1
                  (x + c * s) -
              (wholeLineBUCTrajectoryExtend hT W s).1 (x + c * s)| ^ 2) ≤
                (r s) ^ 2 := by
          intro s hs
          by_cases hs0 : s ≤ 0
          · have hextP : wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n) s =
                wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n
                  ⟨0, le_rfl, hT⟩ := by
              unfold wholeLineBUCTrajectoryExtend
              rw [Set.projIcc_of_le_left hT hs0]
            have hextW : wholeLineBUCTrajectoryExtend hT W s =
                W ⟨0, le_rfl, hT⟩ := by
              unfold wholeLineBUCTrajectoryExtend
              rw [Set.projIcc_of_le_left hT hs0]
            by_cases hn0 : n = 0
            · subst n
              simp [hextW, wholeLineCauchyBUCMildPicardFrom,
                sq_nonneg (r s)]
            · rw [hextP, hextW,
                wholeLineCauchyBUCMildPicardFrom_zero_eq_data_of_ne_zero
                  p hM hT u₀₂ W n hn0,
                wholeLineCauchyBUCMildFixedReference_zero_eq_data
                  p hM hT u₀₁ W hfixed]
              by_cases hsneg : s < 0
              · have hshift := capWeight_shift_sq_integrable_and_integral_le
                    (d := c * s) heta
                    (u₀₂.1.continuous.sub u₀₁.1.continuous)
                    hdata_cap
                calc
                  (∫ x : ℝ, capWeight eta R x *
                      |u₀₂.1 (x + c * s) - u₀₁.1 (x + c * s)| ^ 2) ≤
                      Real.exp (2 * eta * |c * s|) *
                        ∫ x : ℝ, capWeight eta R x *
                          |u₀₂.1 x - u₀₁.1 x| ^ 2 := hshift.2
                  _ ≤ Real.exp (2 * eta * |c * s|) * B₀ ^ 2 :=
                    mul_le_mul_of_nonneg_left hdata_energy (Real.exp_pos _).le
                  _ = (r s) ^ 2 := by
                    simp only [r, if_pos hsneg]
                    rw [mul_pow, ← Real.exp_nat_mul]
                    congr 2
                    ring
              · have hs_eq : s = 0 := le_antisymm hs0 (not_lt.mp hsneg)
                subst s
                simp only [mul_zero, add_zero, r, lt_self_iff_false, ↓reduceIte,
                  Real.exp_zero, mul_one]
                exact hdata_energy.trans ((sq_le_sq₀ hB₀ hB).2 hB₀B)
          · have hspos : 0 < s := lt_of_not_ge hs0
            have hsT : s ≤ T := (le_of_lt hs).trans z.2.2
            let zs : Set.Icc (0 : ℝ) T := ⟨s, hspos.le, hsT⟩
            obtain ⟨Zs, hZsrep, hZsnorm⟩ := ih zs
            have hBs : 0 ≤ B * Real.exp (lambda * s) :=
              mul_nonneg hB (Real.exp_nonneg _)
            have hsenergy := capEnergy_of_wholeLineRealL2_rep
              hBs Zs hZsrep hZsnorm
            rw [wholeLineBUCTrajectoryExtend_eq hT _ zs.2,
              wholeLineBUCTrajectoryExtend_eq hT W zs.2]
            simpa only [zs, r, if_neg (not_lt.mpr hspos.le)] using hsenergy.2
        rcases
            exists_capWeighted_coMoving_bucMildMap_differenceL2_of_variable_cap_history
              p hM hT heta heta_one hB₀ hBT u₀₂ u₀₁
                (wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n) W z hz
                hdata_meas hdata_cap hdata_energy hr hr_closed hr_int hkr_int
                hclose henergy hrBT with
          ⟨Z, hZrep, hZnorm⟩
        have hkernel :
            (∫ s in (0 : ℝ)..z.1,
              (C0 + C1 * (z.1 - s) ^ (-(1 / 2 : ℝ))) * r s) ≤
              B * Real.exp (lambda * z.1) * q := by
          have hbase := intervalIntegral_capKernel_mul_exp_le_dampedMass
            hC0 hC1 hlambda hz.le
          have heq :
              (∫ s in (0 : ℝ)..z.1,
                (C0 + C1 * (z.1 - s) ^ (-(1 / 2 : ℝ))) * r s) =
                B * (∫ s in (0 : ℝ)..z.1,
                  (C0 + C1 * (z.1 - s) ^ (-(1 / 2 : ℝ))) *
                    Real.exp (lambda * s)) := by
            rw [← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr
            intro s hs
            rw [Set.uIcc_of_le hz.le] at hs
            simp only [r, if_neg (not_lt.mpr hs.1)]
            ring
          rw [heq]
          have hmul := mul_le_mul_of_nonneg_left hbase hB
          simpa only [C, q, C0, C1, capMildKernelCommonConstant,
            mul_assoc] using hmul
        have hexpone : 1 ≤ Real.exp (lambda * z.1) := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (mul_nonneg hlambda.le z.2.1)
        have hfinal :
            A + B * Real.exp (lambda * z.1) * q ≤
              B * Real.exp (lambda * z.1) := by
          calc
            A + B * Real.exp (lambda * z.1) * q ≤
                A * Real.exp (lambda * z.1) +
                  B * Real.exp (lambda * z.1) * q := by
              have hAexp : A ≤ A * Real.exp (lambda * z.1) := by
                simpa only [mul_one] using
                  (mul_le_mul_of_nonneg_left hexpone hA)
              exact add_le_add hAexp le_rfl
            _ = (A + q * B) * Real.exp (lambda * z.1) := by ring
            _ = B * Real.exp (lambda * z.1) := by rw [hscalar]
        refine ⟨Z, ?_, ?_⟩
        · rw [hfixed] at hZrep
          simpa only [Nat.succ_eq_add_one,
            wholeLineCauchyBUCMildPicardFrom_succ] using hZrep
        · apply hZnorm.trans
          have hadd : A +
                (∫ s in (0 : ℝ)..z.1,
                  (C0 + C1 * (z.1 - s) ^ (-(1 / 2 : ℝ))) * r s) ≤
              A + B * Real.exp (lambda * z.1) * q :=
            add_le_add le_rfl hkernel
          exact (by simpa only [A, C0, C1] using hadd.trans hfinal)
