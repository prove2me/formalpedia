-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_common_uniform_window_rawDQ_representatives_mildFixedPoint_wave_family
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:45:17.239538+00:00
-- url     : https://prove2.me/submissions/54847f89-549b-484b-8958-ec425bf588e8

import Mathlib
import Theorems.hex_7a.hex_9d.Thm_Chemotaxis_Paper1_capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave
import Theorems.hex_84.hex_8e.Thm_Chemotaxis_Paper1_rawDQPDE_majorants_le_henry_restart
import Theorems.hex_5b.hex_b5.Thm_Chemotaxis_Paper1_target_norm_bound_of_restart_henry_on_fixed_window

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Translate an interval integral on `[a, a + q]` to restart-time
coordinates on `[0, q]`. -/
theorem intervalIntegral_restart_eq
    (a q : ℝ) (f : ℝ → ℝ) :
    (∫ s in a..a + q, f s) = ∫ τ in (0 : ℝ)..q, f (a + τ) := by
  simp
/-- Restart-time change of variables for the constant-plus-inverse-square-root
Volterra kernel. -/
theorem intervalIntegral_restart_invSqrtKernel_eq
    (a q C0 C1 : ℝ) (x : ℝ → ℝ) :
    (∫ s in a..a + q,
        (C0 + C1 * (a + q - s) ^ (-1 / 2 : ℝ)) * x s) =
      ∫ τ in (0 : ℝ)..q,
        (C0 + C1 * (q - τ) ^ (-1 / 2 : ℝ)) * x (a + τ) := by
  rw [intervalIntegral_restart_eq]
  refine intervalIntegral.integral_congr (fun τ _ ↦ ?_)
  congr 3
  ring_nf
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineRealL2Section_coe_ae
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    (((wholeLineRealL2Section g hg_meas hg2 s : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] g s) := by
  exact wholeLineRealL2OfSqIntegrable_coe_ae
    (g s) (hg_meas s) (hg2 s)
theorem wholeLineRealL2Section_norm_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s‖ ^ 2 = ∫ x : ℝ, g s x ^ 2 := by
  exact wholeLineRealL2OfSqIntegrable_norm_sq
    (g s) (hg_meas s) (hg2 s)
/-- The squared distance between two canonical `L²` sections is the concrete
square integral of the difference of their representatives. -/
theorem wholeLineRealL2Section_norm_sub_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s t : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s -
        wholeLineRealL2Section g hg_meas hg2 t‖ ^ 2 =
      ∫ x : ℝ, (g s x - g t x) ^ 2 := by
  let Zs := wholeLineRealL2Section g hg_meas hg2 s
  let Zt := wholeLineRealL2Section g hg_meas hg2 t
  have hrep :
      (((Zs - Zt : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => g s x - g t x) := by
    filter_upwards [
      Lp.coeFn_sub Zs Zt,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 s,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 t]
      with x hsub hs ht
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hs, ht]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zs - Zt) (Zs - Zt) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zs, Zt, pow_two] using hinner.symm
/-- Scalar `L²` convergence of the representatives gives continuity of the
canonical `L²` section.  This is the deterministic replacement for choosing
an unrelated `L²` witness at each time. -/
theorem wholeLineRealL2Section_continuous_of_integral_sub_sq_tendsto_zero
    {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (hlim : ∀ t, Tendsto
      (fun s => ∫ x : ℝ, (g s x - g t x) ^ 2)
      (nhds t) (nhds 0)) :
    Continuous (wholeLineRealL2Section g hg_meas hg2) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hlim t)
  have hsqrt0 : Tendsto
      (fun s => Real.sqrt (∫ x : ℝ, (g s x - g t x) ^ 2))
      (nhds t) (nhds 0) := by
    have hsimpa := hsqrt
    simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
  refine hsqrt0.congr' (Eventually.of_forall fun s => ?_)
  rw [← wholeLineRealL2Section_norm_sub_sq g hg_meas hg2]
  exact Real.sqrt_sq (norm_nonneg _)
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The norm of an `L²` profile remains interval-integrable after translating
the absolute interval `[a, a + q]` to restart coordinates `[0, q]`. -/
theorem wholeLineRealL2_norm_restart_intervalIntegrable
    {P : ℝ → WholeLineRealL2} {a q : ℝ}
    (hP : IntervalIntegrable P volume a (a + q)) :
    IntervalIntegrable (fun τ : ℝ ↦ ‖P (a + τ)‖) volume 0 q := by
  have hshift := hP.norm.comp_add_right a
  simpa [add_comm] using hshift
/-- A bounded interval-integrable scalar profile can be multiplied by the
inverse-square-root heat-gradient kernel without losing interval
integrability. -/
theorem intervalIntegrable_invSqrt_sub_mul_of_abs_le
    {x : ℝ → ℝ} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (hx : IntervalIntegrable x volume 0 r)
    (hbound : ∀ s ∈ Icc (0 : ℝ) r, |x s| ≤ K) :
    IntervalIntegrable
      (fun s : ℝ ↦ (r - s) ^ (-(1 / 2 : ℝ)) * x s) volume 0 r := by
  have hdom : IntervalIntegrable
      (fun s : ℝ ↦ K * (r - s) ^ (-(1 / 2 : ℝ))) volume 0 r :=
    intervalIntegrable_invSqrt_sub.const_mul K
  refine IntervalIntegrable.mono_fun' hdom
    (intervalIntegrable_invSqrt_sub.aestronglyMeasurable_restrict_uIoc.mul
      hx.aestronglyMeasurable_restrict_uIoc) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le hr.le] at hs
  have hsIcc : s ∈ Icc (0 : ℝ) r := ⟨hs.1.le, hs.2⟩
  have hbase : 0 ≤ r - s := sub_nonneg.mpr hs.2
  have hkernel : 0 ≤ (r - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hbase _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkernel]
  simpa [mul_comm] using
    mul_le_mul (hbound s hsIcc) le_rfl hkernel hK
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The sharp Henry profile mass is strictly smaller than one on some
positive subwindow of every prescribed positive horizon. -/
theorem exists_pos_le_henryProfileMass_lt_one
    {H₀ C0 C1 : ℝ}
    (hH₀ : 0 < H₀) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) :
    ∃ H : ℝ, 0 < H ∧ H ≤ H₀ ∧
      2 * C0 * H + Real.pi * C1 * Real.sqrt H < 1 := by
  let mass : ℝ → ℝ := fun H =>
    2 * C0 * H + Real.pi * C1 * Real.sqrt H
  have hcont : ContinuousAt mass 0 := by
    dsimp only [mass]
    fun_prop
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨d, hd, hclose⟩ := hcont 1 (by norm_num)
  let rho : ℝ := min d H₀
  let H : ℝ := rho / 2
  have hrho : 0 < rho := lt_min hd hH₀
  have hH : 0 < H := by
    dsimp only [H]
    linarith
  have hHH₀ : H ≤ H₀ := by
    have hrhoH₀ : rho ≤ H₀ := min_le_right _ _
    dsimp only [H]
    linarith
  have hHd : dist H 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hH]
    have hrhod : rho ≤ d := min_le_left _ _
    dsimp only [H]
    linarith
  have hmass_close := hclose hHd
  have hmass_zero : mass 0 = 0 := by
    simp [mass]
  have hmass_nonneg : 0 ≤ mass H := by
    dsimp only [mass]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC0) hH.le)
      (mul_nonneg
        (mul_nonneg Real.pi_nonneg hC1) (Real.sqrt_nonneg H))
  rw [hmass_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg hmass_nonneg] at hmass_close
  exact ⟨H, hH, hHH₀, by simpa only [mass] using hmass_close⟩
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Remove the fixed positive Henry scaling from a target-time norm bound.
This elementary adapter is useful when the chosen window is shared by a
family and its common unscaled norm ceiling must be exposed explicitly. -/
theorem norm_le_div_sqrt_of_sqrt_mul_norm_le
    {E : Type*} [SeminormedAddCommGroup E]
    {H C : ℝ} {Z : E} (hH : 0 < H)
    (h : Real.sqrt H * ‖Z‖ ≤ C) :
    ‖Z‖ ≤ C / Real.sqrt H := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hH)]
  simpa only [mul_comm] using h
end Chemotaxis.Paper1
end
end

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
theorem capWeight_le_full (eta R z : ℝ) :
    capWeight eta R z ≤ Real.exp (2 * eta * z) := by
  unfold capWeight
  apply div_le_self (Real.exp_pos _).le
  nlinarith [Real.exp_pos (2 * eta * (z - R))]
theorem capWeight_deriv_eq (eta R z : ℝ) :
    deriv (capWeight eta R) z =
      2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R))) :=
  (capWeight_hasDerivAt eta R z).deriv
/-- Full exponential integrability dominates every fixed logistic cap. -/
theorem capWeight_mul_sq_integrable_of_full
    {eta R : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2)) :
    Integrable (fun z => capWeight eta R z * |w z| ^ 2) := by
  refine hfull.mono'
    ((capWeight_continuous eta R).mul (hw.abs.pow 2)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (capWeight_pos eta R z).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (capWeight_le_full eta R z) (sq_nonneg _)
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
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Two-term cap-weighted `L²` lift. -/
theorem capWeighted_twoTerm_l2_bounded
    {eta R Cq C0 : ℝ} (hCq : 0 ≤ Cq) (hC0 : 0 ≤ C0)
    {q d out : ℝ → ℝ}
    (hout_cont : Continuous out)
    (hq : Integrable (fun x => capWeight eta R x * |q x| ^ 2))
    (hd : Integrable (fun x => capWeight eta R x * |d x| ^ 2))
    (hpoint : ∀ x, |out x| ≤ Cq * |q x| + C0 * |d x|) :
    Integrable (fun x => (capWeightSqrt eta R x * out x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) ≤
        2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
  let qw : ℝ → ℝ := fun x => capWeightSqrt eta R x * q x
  let dw : ℝ → ℝ := fun x => capWeightSqrt eta R x * d x
  let ow : ℝ → ℝ := fun x => capWeightSqrt eta R x * out x
  have hqw : Integrable (fun x => qw x ^ 2) := by
    refine hq.congr (Eventually.of_forall fun x => ?_)
    dsimp [qw]
    exact (capWeightSqrt_mul_sq_eq eta R x (q x)).symm
  have hdw : Integrable (fun x => dw x ^ 2) := by
    refine hd.congr (Eventually.of_forall fun x => ?_)
    dsimp [dw]
    exact (capWeightSqrt_mul_sq_eq eta R x (d x)).symm
  have how_cont : Continuous ow := by
    dsimp [ow]
    exact (capWeightSqrt_continuous eta R).mul hout_cont
  have hpoint_w : ∀ x,
      |ow x| ≤ Cq * |qw x| + C0 * |dw x| := by
    intro x
    have hw : 0 ≤ capWeightSqrt eta R x :=
      (capWeightSqrt_pos eta R x).le
    dsimp [ow, qw, dw]
    rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg hw,
      abs_mul, abs_of_nonneg hw]
    calc
      capWeightSqrt eta R x * |out x| ≤
          capWeightSqrt eta R x * (Cq * |q x| + C0 * |d x|) :=
        mul_le_mul_of_nonneg_left (hpoint x) hw
      _ = Cq * (capWeightSqrt eta R x * |q x|) +
          C0 * (capWeightSqrt eta R x * |d x|) := by ring
  have hpoint_sq : ∀ x, ow x ^ 2 ≤
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
    intro x
    have hrhs : 0 ≤ Cq * |qw x| + C0 * |dw x| :=
      add_nonneg (mul_nonneg hCq (abs_nonneg _))
        (mul_nonneg hC0 (abs_nonneg _))
    have hs := (sq_le_sq₀ (abs_nonneg _) hrhs).2 (hpoint_w x)
    calc
      ow x ^ 2 = |ow x| ^ 2 := (sq_abs _).symm
      _ ≤ (Cq * |qw x| + C0 * |dw x|) ^ 2 := hs
      _ ≤ 2 * ((Cq * |qw x|) ^ 2 + (C0 * |dw x|) ^ 2) := add_sq_le
      _ = 2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        ring
  have hdom : Integrable (fun x =>
      2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
    (hqw.const_mul (2 * Cq ^ 2)).add (hdw.const_mul (2 * C0 ^ 2))
  have how : Integrable (fun x => ow x ^ 2) := by
    refine Integrable.mono' hdom (how_cont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  have hqw_eq : (∫ x : ℝ, qw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |q x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (q x)
  have hdw_eq : (∫ x : ℝ, dw x ^ 2) =
      ∫ x : ℝ, capWeight eta R x * |d x| ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      capWeightSqrt_mul_sq_eq eta R x (d x)
  refine ⟨by simpa only [ow] using how, ?_⟩
  calc
    (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) =
        ∫ x : ℝ, ow x ^ 2 := by rfl
    _ ≤ ∫ x : ℝ,
        (2 * Cq ^ 2 * qw x ^ 2 + 2 * C0 ^ 2 * dw x ^ 2) :=
      integral_mono how hdom hpoint_sq
    _ = 2 * Cq ^ 2 * (∫ x : ℝ, qw x ^ 2) +
          2 * C0 ^ 2 * (∫ x : ℝ, dw x ^ 2) := by
      rw [integral_add (hqw.const_mul _) (hdw.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = 2 * Cq ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |q x| ^ 2) +
          2 * C0 ^ 2 *
            (∫ x : ℝ, capWeight eta R x * |d x| ^ 2) := by
      rw [hqw_eq, hdw_eq]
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
/-- A positive differentiable profile with bounded logarithmic derivative
has a globally Lipschitz logarithm. -/
theorem abs_log_profile_sub_le_of_logDerivative_bound
    {U : ℝ → ℝ} {B : ℝ}
    (hUpos : ∀ x, 0 < U x)
    (hUdiff : Differentiable ℝ U)
    (hlog : ∀ x, |deriv U x / U x| ≤ B) :
    ∀ x y, |Real.log (U y) - Real.log (U x)| ≤ B * |y - x| := by
  have hgderiv : ∀ z,
      HasDerivAt (fun q => Real.log (U q)) (deriv U z / U z) z := by
    intro z
    have hcomp := (Real.hasDerivAt_log (ne_of_gt (hUpos z))).comp z
      (hUdiff z).hasDerivAt
    convert hcomp using 1 <;> (try rfl)
    field_simp
  intro x y
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (G := ℝ) (f := fun q => Real.log (U q))
    (s := Set.univ) (x := x) (y := y) (C := B)
    (fun z _ => (hgderiv z).differentiableAt)
    (fun z _ => by
      rw [(hgderiv z).deriv, Real.norm_eq_abs]
      exact hlog z)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using hmv
/-- Exponentiating the logarithmic Lipschitz estimate gives the relative
two-point value bound. -/
theorem profile_value_le_exp_mul_of_logDerivative_bound
    {U : ℝ → ℝ} {B : ℝ}
    (hUpos : ∀ x, 0 < U x)
    (hUdiff : Differentiable ℝ U)
    (hlog : ∀ x, |deriv U x / U x| ≤ B) :
    ∀ x y, U y ≤ Real.exp (B * |y - x|) * U x := by
  intro x y
  have hlogs :=
    abs_log_profile_sub_le_of_logDerivative_bound hUpos hUdiff hlog x y
  have hlogle : Real.log (U y) - Real.log (U x) ≤ B * |y - x| :=
    (le_abs_self _).trans hlogs
  have hexp := Real.exp_le_exp.mpr hlogle
  rw [Real.exp_sub, Real.exp_log (hUpos y), Real.exp_log (hUpos x)] at hexp
  exact (div_le_iff₀ (hUpos x)).mp hexp
/-- Relative spatial increment supplied by a logarithmic-derivative bound.
This is the cancellation factor needed for the singular `1 < m < 2`
four-profile secant estimate. -/
theorem profile_shift_sub_abs_le_mul_self_of_logDerivative_bound
    {U : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hUpos : ∀ x, 0 < U x)
    (hUdiff : Differentiable ℝ U)
    (hlog : ∀ x, |deriv U x / U x| ≤ B) :
    ∀ x h,
      |U (x + h) - U x| ≤
        B * Real.exp (B * |h|) * |h| * U x := by
  intro x h
  let I : Set ℝ := Set.uIcc x (x + h)
  have hdist : ∀ y ∈ I, |y - x| ≤ |h| := by
    intro y hy
    rw [mem_uIcc] at hy
    rcases hy with hy | hy
    · have hh0 : 0 ≤ h := by linarith [hy.1, hy.2]
      rw [abs_of_nonneg hh0, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith
    · have hh0 : h ≤ 0 := by linarith [hy.1, hy.2]
      rw [abs_of_nonpos hh0, abs_of_nonpos (sub_nonpos.mpr hy.2)]
      linarith
  have hUratio : ∀ y ∈ I,
      U y ≤ Real.exp (B * |h|) * U x := by
    intro y hy
    have hbase :=
      profile_value_le_exp_mul_of_logDerivative_bound hUpos hUdiff hlog x y
    have hexp : Real.exp (B * |y - x|) ≤ Real.exp (B * |h|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hdist y hy) hB)
    exact hbase.trans
      (mul_le_mul_of_nonneg_right hexp (hUpos x).le)
  have hderiv : ∀ y ∈ I,
      ‖deriv U y‖ ≤ B * Real.exp (B * |h|) * U x := by
    intro y hy
    have hdiv := hlog y
    have hUy := hUpos y
    have habsderiv : |deriv U y| ≤ B * U y := by
      have hmul := mul_le_mul_of_nonneg_right hdiv hUy.le
      rw [abs_div, abs_of_pos hUy,
        div_mul_cancel₀ _ (ne_of_gt hUy)] at hmul
      exact hmul
    rw [Real.norm_eq_abs]
    exact habsderiv.trans (by
      simpa [mul_assoc] using
        (mul_le_mul_of_nonneg_left (hUratio y hy) hB))
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (G := ℝ) (f := U) (s := I)
    (x := x) (y := x + h)
    (C := B * Real.exp (B * |h|) * U x)
    (fun y _ => hUdiff y) hderiv (by
      dsimp only [I]
      exact convex_uIcc x (x + h))
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using hmv
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_spatialDifferenceQuotient_integrable_of_value
    {eta R h : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2)) :
    Integrable (fun x : ℝ =>
        capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) ∧
      (∫ x : ℝ,
          capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) ≤
        2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) + 1) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
  have _ := hh
  have hshift := capWeight_shift_sq_integrable_and_integral_le
    (eta := eta) (R := R) (d := h) heta hw hvalue
  let q : ℝ → ℝ := fun x => w (x + h)
  let d : ℝ → ℝ := w
  let out : ℝ → ℝ := spatialDifferenceQuotient h w
  have hhinv : 0 ≤ |h⁻¹| := abs_nonneg _
  have hout_cont : Continuous out := by
    dsimp [out, spatialDifferenceQuotient]
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hpoint : ∀ x, |out x| ≤ |h⁻¹| * |q x| + |h⁻¹| * |d x| := by
    intro x
    dsimp [out, q, d, spatialDifferenceQuotient]
    rw [div_eq_mul_inv, abs_mul]
    calc
      |w (x + h) - w x| * |h⁻¹| ≤
          (|w (x + h)| + |w x|) * |h⁻¹| :=
        mul_le_mul_of_nonneg_right (abs_sub _ _ ) (abs_nonneg _)
      _ = |h⁻¹| * |w (x + h)| + |h⁻¹| * |w x| := by ring
  have hcore := capWeighted_twoTerm_l2_bounded
    (eta := eta) (R := R) hhinv hhinv hout_cont
    (by simpa only [q] using hshift.1)
    (by simpa only [d] using hvalue) hpoint
  have hout : Integrable (fun x : ℝ =>
      capWeight eta R x * |spatialDifferenceQuotient h w x| ^ 2) := by
    refine hcore.1.congr (Eventually.of_forall fun x => ?_)
    exact capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) =
        ∫ x : ℝ,
          (capWeightSqrt eta R x * spatialDifferenceQuotient h w x) ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        (capWeightSqrt_mul_sq_eq eta R x
          (spatialDifferenceQuotient h w x)).symm
    _ ≤ 2 * |h⁻¹| ^ 2 *
          (∫ x : ℝ, capWeight eta R x * |w (x + h)| ^ 2) +
        2 * |h⁻¹| ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
      simpa only [out, q, d] using hcore.2
    _ ≤ 2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2) +
        2 * |h⁻¹| ^ 2 *
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hshift.2
          (mul_nonneg (by norm_num) (sq_nonneg _))) le_rfl
    _ = 2 * |h⁻¹| ^ 2 *
          (Real.exp (2 * eta * |h|) + 1) *
            ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by ring
end Chemotaxis.Paper1
end
end

section
noncomputable section
namespace Chemotaxis.Paper1
theorem profile_shift_quotient_le_convex_of_logDerivative_bound
    {U : ℝ → ℝ} {B h x : ℝ}
    (hB : 0 ≤ B)
    (hUpos : ∀ y, 0 < U y)
    (hUdiff : Differentiable ℝ U)
    (hlog : ∀ y, |deriv U y / U y| ≤ B)
    (hh : h ≠ 0) :
    ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        (B * Real.exp (2 * B * |h|)) *
          (tau * U (x + h) + (1 - tau) * U x) := by
  intro tau htau
  let a : ℝ := B * |h|
  have ha : 0 ≤ a := mul_nonneg hB (abs_nonneg h)
  have hshift := profile_shift_sub_abs_le_mul_self_of_logDerivative_bound
    hB hUpos hUdiff hlog x h
  have hquot :
      |(U (x + h) - U x) / h| ≤ B * Real.exp a * U x := by
    rw [abs_div]
    have hhabs : 0 < |h| := abs_pos.mpr hh
    apply (div_le_iff₀ hhabs).2
    dsimp [a]
    calc
      |U (x + h) - U x| ≤
          B * Real.exp (B * |h|) * |h| * U x := hshift
      _ = (B * Real.exp (B * |h|) * U x) * |h| := by ring
  have hback :=
    profile_value_le_exp_mul_of_logDerivative_bound hUpos hUdiff hlog
      (x + h) x
  have habs : |x - (x + h)| = |h| := by
    rw [show x - (x + h) = -h by ring, abs_neg]
  rw [habs] at hback
  have hU2lower : Real.exp (-a) * U x ≤ U (x + h) := by
    calc
      Real.exp (-a) * U x ≤
          Real.exp (-a) * (Real.exp a * U (x + h)) :=
        mul_le_mul_of_nonneg_left hback (Real.exp_nonneg _)
      _ = U (x + h) := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
        simp
  have hexp_le : Real.exp (-a) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hU1lower : Real.exp (-a) * U x ≤ U x := by
    simpa using mul_le_mul_of_nonneg_right hexp_le (hUpos x).le
  have hcombo :
      Real.exp (-a) * U x ≤
        tau * U (x + h) + (1 - tau) * U x := by
    calc
      Real.exp (-a) * U x =
          tau * (Real.exp (-a) * U x) +
            (1 - tau) * (Real.exp (-a) * U x) := by ring
      _ ≤ tau * U (x + h) + (1 - tau) * U x := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hU2lower htau.1)
          (mul_le_mul_of_nonneg_left hU1lower
            (sub_nonneg.mpr htau.2))
  calc
    |(U (x + h) - U x) / h| ≤ B * Real.exp a * U x := hquot
    _ = (B * Real.exp (2 * a)) * (Real.exp (-a) * U x) := by
      have he : Real.exp (2 * a) * Real.exp (-a) = Real.exp a := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [show (B * Real.exp (2 * a)) * (Real.exp (-a) * U x) =
          B * (Real.exp (2 * a) * Real.exp (-a)) * U x by ring,
        he]
    _ ≤ (B * Real.exp (2 * a)) *
        (tau * U (x + h) + (1 - tau) * U x) := by
      exact mul_le_mul_of_nonneg_left hcombo
        (mul_nonneg hB (Real.exp_nonneg _))
    _ = (B * Real.exp (2 * B * |h|)) *
        (tau * U (x + h) + (1 - tau) * U x) := by
      dsimp [a]
      rw [show 2 * (B * |h|) = 2 * B * |h| by ring]
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
 def wholeLineBUCSpatialCutoff
    (n : ℕ) (F : WholeLineBUC) (x : ℝ) : ℝ :=
  (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator F.1 x
 theorem wholeLineBUCSpatialCutoff_aestronglyMeasurable
    (n : ℕ) (F : WholeLineBUC) :
    AEStronglyMeasurable (wholeLineBUCSpatialCutoff n F) volume := by
  exact F.1.continuous.aestronglyMeasurable.indicator measurableSet_Icc
 theorem wholeLineBUCSpatialCutoff_sq_integrable
    (n : ℕ) (F : WholeLineBUC) :
    Integrable (fun x : ℝ => wholeLineBUCSpatialCutoff n F x ^ 2) volume := by
  let A : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)
  have hbase : IntegrableOn (fun x : ℝ => F.1 x ^ 2) A volume := by
    refine Measure.integrableOn_of_bounded
      (s := A) (μ := volume) (f := fun x : ℝ => F.1 x ^ 2)
      (M := ‖F‖ ^ 2) ?_ ?_ ?_
    · simp [A, Real.volume_Icc]
    · exact F.1.continuous.pow 2 |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sq]
      exact sq_le_sq.mpr (by
        simpa only [abs_of_nonneg (norm_nonneg F)] using
          WholeLineBUC.abs_apply_le_norm F x)
  have hi := hbase.integrable_indicator measurableSet_Icc
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only [wholeLineBUCSpatialCutoff, Set.indicator_apply]
  split_ifs <;> simp
 theorem wholeLineBUCSpatialCutoff_sub_sq_integral_eq
    (n : ℕ) (F G : WholeLineBUC) :
    (∫ x : ℝ, (wholeLineBUCSpatialCutoff n F x -
        wholeLineBUCSpatialCutoff n G x) ^ 2) =
      ∫ x in Set.Icc (-(n : ℝ)) (n : ℝ), (F.1 x - G.1 x) ^ 2 := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [wholeLineBUCSpatialCutoff, Set.indicator_apply]
    split_ifs <;> simp
 theorem wholeLineBUCSpatialCutoff_sub_sq_integral_le
    (n : ℕ) (F G : WholeLineBUC) :
    (∫ x : ℝ, (wholeLineBUCSpatialCutoff n F x -
        wholeLineBUCSpatialCutoff n G x) ^ 2) ≤
      (2 * n : ℝ) * ‖F - G‖ ^ 2 := by
  rw [wholeLineBUCSpatialCutoff_sub_sq_integral_eq]
  have hcont : AEStronglyMeasurable (fun x : ℝ => (F.1 x - G.1 x) ^ 2) volume :=
    (F.1.continuous.sub G.1.continuous).pow 2 |>.aestronglyMeasurable
  have hfun : IntegrableOn (fun x : ℝ => (F.1 x - G.1 x) ^ 2)
      (Set.Icc (-(n : ℝ)) (n : ℝ)) volume := by
    refine Measure.integrableOn_of_bounded
      (s := Set.Icc (-(n : ℝ)) (n : ℝ)) (μ := volume)
      (f := fun x : ℝ => (F.1 x - G.1 x) ^ 2)
      (M := ‖F - G‖ ^ 2) ?_ hcont ?_
    · simp [Real.volume_Icc]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      have hpoint : |F.1 x - G.1 x| ≤ ‖F - G‖ := by
        exact WholeLineBUC.abs_apply_le_norm (F - G) x
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hpoint
  have hconst : IntegrableOn (fun _x : ℝ => ‖F - G‖ ^ 2)
      (Set.Icc (-(n : ℝ)) (n : ℝ)) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  calc
    (∫ x in Set.Icc (-(n : ℝ)) (n : ℝ), (F.1 x - G.1 x) ^ 2) ≤
        ∫ _x in Set.Icc (-(n : ℝ)) (n : ℝ), ‖F - G‖ ^ 2 := by
      apply setIntegral_mono_on hfun hconst
      · exact measurableSet_Icc
      · intro x hx
        have hpoint : |F.1 x - G.1 x| ≤ ‖F - G‖ := by
          exact WholeLineBUC.abs_apply_le_norm (F - G) x
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hpoint
    _ = (2 * n : ℝ) * ‖F - G‖ ^ 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [ENNReal.toReal_ofReal (by linarith :
        (0 : ℝ) ≤ (n : ℝ) - -(n : ℝ))]
      simp only [smul_eq_mul]
      ring
 theorem wholeLineBUC_norm_sub_eq_dist (F G : WholeLineBUC) :
    ‖F - G‖ = dist F G := by
  change ‖(F - G).1‖ = dist F.1 G.1
  change ‖F.1 - G.1‖ = dist F.1 G.1
  exact (dist_eq_norm F.1 G.1).symm
 theorem wholeLineRealL2Section_cutoff_continuous
    (n : ℕ) {F : ℝ → WholeLineBUC} (hF : Continuous F) :
    Continuous (wholeLineRealL2Section
      (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
      (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
      (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s))) := by
  apply wholeLineRealL2Section_continuous_of_integral_sub_sq_tendsto_zero
  intro t
  apply squeeze_zero
  · intro s
    exact integral_nonneg fun _x => sq_nonneg _
  · intro s
    exact wholeLineBUCSpatialCutoff_sub_sq_integral_le n (F s) (F t)
  · have hnorm : Tendsto (fun s => ‖F s - F t‖)
        (nhds t) (nhds 0) := by
      simpa only [wholeLineBUC_norm_sub_eq_dist, dist_self] using
        (hF.continuousAt.dist
          (continuousAt_const : ContinuousAt (fun _s : ℝ => F t) t))
    have hsq : Tendsto (fun s => ‖F s - F t‖ ^ 2)
        (nhds t) (nhds 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hnorm.pow 2
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hsq : Tendsto
        (fun s => (2 * n : ℝ) * ‖F s - F t‖ ^ 2)
        (nhds t) (nhds ((2 * n : ℝ) * 0)))
 theorem wholeLineBUCSpatialCutoff_eventually_eq
    (F : WholeLineBUC) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, wholeLineBUCSpatialCutoff n F x = F.1 x := by
  rcases exists_nat_ge |x| with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxabs : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := by
    exact ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hxabs⟩
  exact Set.indicator_of_mem hx _
 theorem wholeLineRealL2OfSqIntegrable_norm_sub_sq
    (f g : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x : ℝ => f x ^ 2) volume)
    (hg2 : Integrable (fun x : ℝ => g x ^ 2) volume) :
    ‖wholeLineRealL2OfSqIntegrable f hf_meas hf2 -
        wholeLineRealL2OfSqIntegrable g hg_meas hg2‖ ^ 2 =
      ∫ x : ℝ, (f x - g x) ^ 2 := by
  let Zf := wholeLineRealL2OfSqIntegrable f hf_meas hf2
  let Zg := wholeLineRealL2OfSqIntegrable g hg_meas hg2
  have hrep : (((Zf - Zg : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => f x - g x) := by
    filter_upwards [Lp.coeFn_sub Zf Zg,
      wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf2,
      wholeLineRealL2OfSqIntegrable_coe_ae g hg_meas hg2]
      with x hsub hf hg
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hf, hg]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zf - Zg) (Zf - Zg) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zf, Zg, pow_two] using hinner.symm
 theorem wholeLineRealL2Section_cutoff_tendsto
    {F : ℝ → WholeLineBUC}
    (hF2 : ∀ s, Integrable (fun x : ℝ => F s |>.1 x ^ 2) volume)
    (s : ℝ) :
    Tendsto
      (fun n => wholeLineRealL2Section
        (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s)
      atTop
      (nhds (wholeLineRealL2Section
        (fun s x => F s |>.1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2 s)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hint : Tendsto
      (fun n => ∫ x : ℝ,
        (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2)
      atTop (nhds 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun n x =>
        (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2)
      (f := fun _x : ℝ => 0)
      (fun x : ℝ => (F s).1 x ^ 2)
      (fun n => by
        exact (((wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s)).sub
          (F s).1.continuous.aestronglyMeasurable).pow 2))
      (hF2 s)
      (fun n => Eventually.of_forall fun x => by
        change |(wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2| ≤
          (F s).1 x ^ 2
        rw [abs_sq]
        by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
        · rw [wholeLineBUCSpatialCutoff, Set.indicator_of_mem hx]
          simpa using sq_nonneg ((F s).1 x)
        · rw [wholeLineBUCSpatialCutoff, Set.indicator_of_notMem hx]
          simp)
      (Eventually.of_forall fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [wholeLineBUCSpatialCutoff_eventually_eq (F s) x]
          with n hn
        rw [hn, sub_self, zero_pow (by norm_num : 2 ≠ 0)])
    simpa only [integral_zero] using hdom
  have hsq : Tendsto
      (fun n => ‖wholeLineRealL2Section
          (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => (F s).1 x)
          (fun s => (F s).1.continuous.aestronglyMeasurable)
          hF2 s‖ ^ 2) atTop (nhds 0) := by
    have heq : ∀ n,
        ‖wholeLineRealL2Section
            (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
            (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
            (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
          wholeLineRealL2Section
            (fun s x => (F s).1 x)
            (fun s => (F s).1.continuous.aestronglyMeasurable)
            hF2 s‖ ^ 2 =
          ∫ x : ℝ,
            (wholeLineBUCSpatialCutoff n (F s) x - (F s).1 x) ^ 2 := by
      intro n
      exact wholeLineRealL2OfSqIntegrable_norm_sub_sq
        _ _ _ _ _ _
    exact hint.congr' (Eventually.of_forall fun n => (heq n).symm)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hsqrt' : Tendsto
      (fun n => Real.sqrt (‖wholeLineRealL2Section
          (fun _s x => wholeLineBUCSpatialCutoff n (F s) x)
          (fun _s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
          (fun _s => wholeLineBUCSpatialCutoff_sq_integrable n (F s)) s -
        wholeLineRealL2Section
          (fun s x => (F s).1 x)
          (fun s => (F s).1.continuous.aestronglyMeasurable)
          hF2 s‖ ^ 2)) atTop (nhds 0) := by
    have hsimpa := hsqrt; simp only [Real.sqrt_zero] at hsimpa ⊢; exact hsimpa
  exact hsqrt'.congr' (Eventually.of_forall fun n => by
    rw [Real.sqrt_sq (norm_nonneg _)])
/-- A continuous BUC-valued history with square-integrable slices has a
canonical strongly measurable `L²(ℝ)` history.  No `L²` continuity in time is
assumed: compact spatial cutoffs provide measurable approximants. -/
theorem wholeLineRealL2Section_aestronglyMeasurable_of_continuous_buc
    {F : ℝ → WholeLineBUC} (hF : Continuous F)
    (hF2 : ∀ s, Integrable (fun x : ℝ => (F s).1 x ^ 2) volume) :
    AEStronglyMeasurable
      (wholeLineRealL2Section
        (fun s x => (F s).1 x)
        (fun s => (F s).1.continuous.aestronglyMeasurable)
        hF2) volume := by
  have hmeas : ∀ n, StronglyMeasurable
      (wholeLineRealL2Section
        (fun s x => wholeLineBUCSpatialCutoff n (F s) x)
        (fun s => wholeLineBUCSpatialCutoff_aestronglyMeasurable n (F s))
        (fun s => wholeLineBUCSpatialCutoff_sq_integrable n (F s))) := fun n =>
    (wholeLineRealL2Section_cutoff_continuous n hF).stronglyMeasurable
  exact (stronglyMeasurable_of_tendsto atTop hmeas
    (tendsto_pi_nhds.2 fun s => wholeLineRealL2Section_cutoff_tendsto hF2 s)).aestronglyMeasurable
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A logarithmic-derivative bound and a profile ceiling give a quotient
ceiling uniform for all steps of size at most one. -/
theorem profile_spatialDifferenceQuotient_le_of_logDerivative_bound
    {U : ℝ → ℝ} {B M h : ℝ}
    (hB : 0 ≤ B)
    (hUpos : ∀ x, 0 < U x)
    (hUle : ∀ x, U x ≤ M)
    (hUdiff : Differentiable ℝ U)
    (hlog : ∀ x, |deriv U x / U x| ≤ B)
    (hh : h ≠ 0) (hh_one : |h| ≤ 1) :
    ∀ x, |spatialDifferenceQuotient h U x| ≤
      B * Real.exp (2 * B) * M := by
  intro x
  have hraw := profile_shift_quotient_le_convex_of_logDerivative_bound
    (x := x) hB hUpos hUdiff hlog hh (0 : ℝ)
    (by constructor <;> norm_num)
  have hexp : Real.exp (2 * B * |h|) ≤ Real.exp (2 * B) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    |spatialDifferenceQuotient h U x| =
        |(U (x + h) - U x) / h| := rfl
    _ ≤ (B * Real.exp (2 * B * |h|)) * U x := by
      norm_num at hraw ⊢
      exact hraw
    _ ≤ (B * Real.exp (2 * B)) * U x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp hB) (hUpos x).le
    _ ≤ (B * Real.exp (2 * B)) * M :=
      mul_le_mul_of_nonneg_left (hUle x)
        (mul_nonneg hB (Real.exp_nonneg _))
    _ = B * Real.exp (2 * B) * M := by ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- An exact cap-weighted value bound and quotient bound assemble into an
honest `L²` representative of the conjugated raw quotient. -/
theorem exists_capWeighted_rawSpatialDifferenceQuotientL2
    {eta R h B0 B1 : ℝ}
    (heta : 0 ≤ eta) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2))
    (hvalue_bound : (∫ x : ℝ,
      capWeight eta R x * |w x| ^ 2) ≤ B0 ^ 2)
    (hquot : Integrable (fun x : ℝ => capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2))
    (hquot_bound : (∫ x : ℝ, capWeight eta R x *
      |spatialDifferenceQuotient h w x| ^ 2) ≤ B1 ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        (eta * w x + spatialDifferenceQuotient h w x)) ∧
      ‖Z‖ ≤ eta * B0 + B1 := by
  let g0 : ℝ → ℝ := fun x => capWeightSqrt eta R x * w x
  let g1 : ℝ → ℝ := fun x => capWeightSqrt eta R x *
    spatialDifferenceQuotient h w x
  have hg0_cont : Continuous g0 := by
    exact (capWeightSqrt_continuous eta R).mul hw
  have hq_cont : Continuous (spatialDifferenceQuotient h w) := by
    unfold spatialDifferenceQuotient
    exact ((hw.comp (continuous_id.add continuous_const)).sub hw).div_const h
  have hg1_cont : Continuous g1 :=
    (capWeightSqrt_continuous eta R).mul hq_cont
  have hg0_sq : Integrable (fun x : ℝ => g0 x ^ 2) := by
    refine hvalue.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x (w x)).symm
  have hg1_sq : Integrable (fun x : ℝ => g1 x ^ 2) := by
    refine hquot.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x
      (spatialDifferenceQuotient h w x)).symm
  let Z0 : WholeLineRealL2 := wholeLineRealL2OfSqIntegrable
    g0 hg0_cont.aestronglyMeasurable hg0_sq
  let Z1 : WholeLineRealL2 := wholeLineRealL2OfSqIntegrable
    g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_rep : ((Z0 : ℝ → ℝ) =ᵐ[volume] g0) :=
    wholeLineRealL2OfSqIntegrable_coe_ae
      g0 hg0_cont.aestronglyMeasurable hg0_sq
  have hZ1_rep : ((Z1 : ℝ → ℝ) =ᵐ[volume] g1) :=
    wholeLineRealL2OfSqIntegrable_coe_ae
      g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_norm_sq : ‖Z0‖ ^ 2 = ∫ x : ℝ, g0 x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq
      g0 hg0_cont.aestronglyMeasurable hg0_sq
  have hZ1_norm_sq : ‖Z1‖ ^ 2 = ∫ x : ℝ, g1 x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq
      g1 hg1_cont.aestronglyMeasurable hg1_sq
  have hZ0_norm : ‖Z0‖ ≤ B0 := by
    apply (sq_le_sq₀ (norm_nonneg Z0) hB0).mp
    rw [hZ0_norm_sq]
    calc
      (∫ x : ℝ, g0 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x (w x)
      _ ≤ B0 ^ 2 := hvalue_bound
  have hZ1_norm : ‖Z1‖ ≤ B1 := by
    apply (sq_le_sq₀ (norm_nonneg Z1) hB1).mp
    rw [hZ1_norm_sq]
    calc
      (∫ x : ℝ, g1 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x *
            |spatialDifferenceQuotient h w x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x
            (spatialDifferenceQuotient h w x)
      _ ≤ B1 ^ 2 := hquot_bound
  let Z : WholeLineRealL2 := eta • Z0 + Z1
  refine ⟨Z, ?_, ?_⟩
  · have hsmul : (((eta • Z0 : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => eta * Z0 x) := by
      exact Lp.coeFn_smul eta Z0
    have hadd : ((Z : ℝ → ℝ) =ᵐ[volume]
        fun x => (eta • Z0) x + Z1 x) := by
      exact Lp.coeFn_add (eta • Z0) Z1
    filter_upwards [hsmul, hadd, hZ0_rep, hZ1_rep]
      with x hsmulx haddx h0 h1
    rw [haddx, hsmulx, h0, h1]
    dsimp only [g0, g1]
    ring
  · calc
      ‖Z‖ ≤ ‖eta • Z0‖ + ‖Z1‖ := by
        simpa only [Z] using norm_add_le (eta • Z0) Z1
      _ = eta * ‖Z0‖ + ‖Z1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg heta]
      _ ≤ eta * B0 + B1 :=
        add_le_add (mul_le_mul_of_nonneg_left hZ0_norm heta) hZ1_norm
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightSqrtMulBUC_dist_le
    (eta R : ℝ) (heta : 0 ≤ eta) (u v : WholeLineBUC) :
    dist (capWeightSqrtMulBUC eta R heta u)
        (capWeightSqrtMulBUC eta R heta v) ≤
      Real.exp (eta * R) * dist u v := by
  change dist
      (capWeightSqrtMulBUC eta R heta u).1
      (capWeightSqrtMulBUC eta R heta v).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |capWeightSqrt eta R x * u.1 x -
      capWeightSqrt eta R x * v.1 x| ≤ _
  rw [← mul_sub, abs_mul]
  have hpoint : |u.1 x - v.1 x| ≤ dist u v := by
    change dist (u.1 x) (v.1 x) ≤ dist u.1 v.1
    exact BoundedContinuousFunction.dist_coe_le_dist x
  exact mul_le_mul
    (by
      rw [abs_of_pos (capWeightSqrt_pos eta R x)]
      exact capWeightSqrt_le_plateau eta R x)
    hpoint (abs_nonneg _) (Real.exp_pos _).le
theorem capWeightSqrtMulBUC_lipschitz
    (eta R : ℝ) (heta : 0 ≤ eta) :
    LipschitzWith (Real.toNNReal (Real.exp (eta * R)))
      (capWeightSqrtMulBUC eta R heta) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact capWeightSqrtMulBUC_dist_le eta R heta u v
theorem wholeLineBUCPointwiseSub_dist_le
    (u₂ u₁ v₂ v₁ : WholeLineBUC) :
    dist (wholeLineBUCPointwiseSub u₂ u₁)
        (wholeLineBUCPointwiseSub v₂ v₁) ≤
      dist u₂ v₂ + dist u₁ v₁ := by
  change dist (wholeLineBUCPointwiseSub u₂ u₁).1
      (wholeLineBUCPointwiseSub v₂ v₁).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤ _
  calc
    |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤
        |u₂.1 x - v₂.1 x| + |u₁.1 x - v₁.1 x| := by
      rw [show (u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x) =
        (u₂.1 x - v₂.1 x) - (u₁.1 x - v₁.1 x) by ring]
      exact abs_sub _ _
    _ ≤ dist u₂ v₂ + dist u₁ v₁ := by
      apply add_le_add
      · change dist (u₂.1 x) (v₂.1 x) ≤ dist u₂.1 v₂.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
      · change dist (u₁.1 x) (v₁.1 x) ≤ dist u₁.1 v₁.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
theorem wholeLineBUCPointwiseSub_continuousOn
    {f g : ℝ → WholeLineBUC} {S : Set ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s => wholeLineBUCPointwiseSub (f s) (g s)) S := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  obtain ⟨δf, hδf, hfmod⟩ := (Metric.continuousWithinAt_iff.mp (hf s hs))
    (eps / 2) (by linarith)
  obtain ⟨δg, hδg, hgmod⟩ := (Metric.continuousWithinAt_iff.mp (hg s hs))
    (eps / 2) (by linarith)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro y hyS hys
  have hfy := hfmod hyS (lt_of_lt_of_le hys (min_le_left _ _))
  have hgy := hgmod hyS (lt_of_lt_of_le hys (min_le_right _ _))
  exact lt_of_le_of_lt
    (wholeLineBUCPointwiseSub_dist_le (f y) (g y) (f s) (g s))
    (by linarith)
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
end Chemotaxis.Paper1
end
end

section
open MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A cap-weighted value bound produces an honest `L²` representative of the
conjugated raw spatial quotient at every fixed nonzero step.  The displayed
constant may depend on the step, but is independent of the cap radius. -/
theorem exists_capWeighted_rawSpatialDifferenceQuotientL2_of_value
    {eta R h B0 : ℝ}
    (heta : 0 ≤ eta) (hh : h ≠ 0) (hB0 : 0 ≤ B0)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hvalue : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2))
    (hvalue_bound : (∫ x : ℝ,
      capWeight eta R x * |w x| ^ 2) ≤ B0 ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        (eta * w x + spatialDifferenceQuotient h w x)) ∧
      ‖Z‖ ≤ eta * B0 +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * B0 := by
  let C : ℝ :=
    2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)
  let B1 : ℝ := Real.sqrt C * B0
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hB1 : 0 ≤ B1 :=
    mul_nonneg (Real.sqrt_nonneg C) hB0
  have hquot := capWeight_spatialDifferenceQuotient_integrable_of_value
    heta hh hw hvalue
  have hquot_bound :
      (∫ x : ℝ, capWeight eta R x *
        |spatialDifferenceQuotient h w x| ^ 2) ≤ B1 ^ 2 := by
    calc
      (∫ x : ℝ, capWeight eta R x *
          |spatialDifferenceQuotient h w x| ^ 2) ≤
          C * ∫ x : ℝ, capWeight eta R x * |w x| ^ 2 := by
            simpa only [C] using hquot.2
      _ ≤ C * B0 ^ 2 :=
        mul_le_mul_of_nonneg_left hvalue_bound hC
      _ = B1 ^ 2 := by
        dsimp only [B1]
        rw [mul_pow, Real.sq_sqrt hC]
  simpa only [B1, C] using
    exists_capWeighted_rawSpatialDifferenceQuotientL2
      heta hB0 hB1 hw hvalue hvalue_bound hquot.1 hquot_bound
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The logarithmic-derivative relative quotient estimate is uniform over
all nonzero spatial steps of absolute value at most one. -/
theorem profile_shift_quotient_le_convex_uniform_of_logDerivative_bound
    {U : ℝ → ℝ} {B h : ℝ}
    (hB : 0 ≤ B)
    (hUpos : ∀ y, 0 < U y)
    (hUdiff : Differentiable ℝ U)
    (hlog : ∀ y, |deriv U y / U y| ≤ B)
    (hh : h ≠ 0) (hh_one : |h| ≤ 1) :
    ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        (B * Real.exp (2 * B)) *
          (tau * U (x + h) + (1 - tau) * U x) := by
  intro x tau htau
  have hraw := profile_shift_quotient_le_convex_of_logDerivative_bound
    hB hUpos hUdiff hlog hh (x := x) tau htau
  have hexp : Real.exp (2 * B * |h|) ≤ Real.exp (2 * B) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcombo : 0 ≤ tau * U (x + h) + (1 - tau) * U x := by
    exact add_nonneg
      (mul_nonneg htau.1 (hUpos (x + h)).le)
      (mul_nonneg (sub_nonneg.mpr htau.2) (hUpos x).le)
  exact hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp hB) hcombo)
end Chemotaxis.Paper1
end
end

section
open Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Full exponential H0 control dominates the value energy at every fixed
logistic cap, with the same bound. -/
theorem capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
    {eta R F : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2 := by
  have hcap : Integrable (fun x : ℝ =>
      capWeight eta R x * |w x| ^ 2) :=
    capWeight_mul_sq_integrable_of_full hw hfull
  refine ⟨hcap, ?_⟩
  calc
    (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤
        ∫ x : ℝ, Real.exp (2 * eta * x) * |w x| ^ 2 := by
      apply integral_mono hcap hfull
      intro x
      exact mul_le_mul_of_nonneg_right
        (capWeight_le_full eta R x) (sq_nonneg _)
    _ ≤ F ^ 2 := hfull_energy
/-- Full exponential H0 control produces the crude fixed-step raw-DQ cap
bound.  The displayed constant depends on the step but not on the cap
radius. -/
theorem capWeighted_rawSpatialDifferenceQuotient_integrable_and_energy_le_of_fullWeightedL2
    {eta R h F : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    Integrable (fun x : ℝ => capWeight eta R x *
      |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤
      (eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2 := by
  have hvalue :=
    capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
      (R := R) hw hfull hfull_energy
  obtain ⟨Z, hZrep, hZnorm⟩ :=
    exists_capWeighted_rawSpatialDifferenceQuotientL2_of_value
      heta hh hF hw hvalue.1 hvalue.2
  have hK : 0 ≤ eta * F +
      Real.sqrt
        (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F :=
    add_nonneg (mul_nonneg heta hF)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hcap := capEnergy_of_wholeLineRealL2_rep hK Z
    (by simpa only [rawSpatialDifferenceQuotient] using hZrep) hZnorm
  exact hcap
/-- Bundled fixed-cap value/raw-DQ inputs obtained from one exact-weight H0
bound. -/
theorem capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
    {eta R h F : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2))
    (hfull_energy : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |w x| ^ 2) ≤ F ^ 2) :
    (Integrable (fun x : ℝ => capWeight eta R x * |w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x * |w x| ^ 2) ≤ F ^ 2) ∧
    (Integrable (fun x : ℝ => capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h w x| ^ 2) ≤
      (eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2) := by
  exact ⟨
    capWeighted_value_integrable_and_energy_le_of_fullWeightedL2
      (R := R) hw hfull hfull_energy,
    capWeighted_rawSpatialDifferenceQuotient_integrable_and_energy_le_of_fullWeightedL2
      (R := R) heta hh hF hw hfull hfull_energy⟩
/-- Uniform-in-time exact-weight H0 control supplies the four hypotheses used
by the one-step raw-DQ histories, simultaneously for every cap radius. -/
theorem capWeighted_value_rawDQ_window_hypotheses_of_fullWeightedL2
    {eta h F H : ℝ} (heta : 0 ≤ eta) (hh : h ≠ 0) (hF : 0 ≤ F)
    {w : ℝ → ℝ → ℝ}
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) H, Continuous (w s))
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) H,
      Integrable (fun x : ℝ =>
        Real.exp (2 * eta * x) * |w s x| ^ 2))
    (hfull_energy : ∀ s ∈ Set.Icc (0 : ℝ) H,
      (∫ x : ℝ, Real.exp (2 * eta * x) * |w s x| ^ 2) ≤ F ^ 2) :
    ∀ R : ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) H,
        Integrable (fun x : ℝ => capWeight eta R x * |w s x| ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) H,
        Integrable (fun x : ℝ => capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (w s) x| ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) H,
        (∫ x : ℝ, capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (w s) x| ^ 2) ≤
        (eta * F +
          Real.sqrt
            (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) H,
        (∫ x : ℝ, capWeight eta R x * |w s x| ^ 2) ≤ F ^ 2) := by
  intro R
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta hh hF (hw s hs) (hfull s hs)
        (hfull_energy s hs)).1.1
  · intro s hs
    exact (capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta hh hF (hw s hs) (hfull s hs)
        (hfull_energy s hs)).2.1
  · intro s hs
    exact (capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta hh hF (hw s hs) (hfull s hs)
        (hfull_energy s hs)).2.2
  · intro s hs
    exact (capWeighted_value_rawDQ_hypotheses_of_fullWeightedL2
      (R := R) heta hh hF (hw s hs) (hfull s hs)
        (hfull_energy s hs)).1.2
/-- Canonical co-moving specialization of the preceding window producer.
Its output order is exactly `hvalue`, `hraw`, `hraw_energy`,
`hvalue_energy` from the one-step raw-DQ history interface. -/
theorem capWeighted_coMoving_value_rawDQ_window_hypotheses_of_fullWeightedL2
    {T eta h c F : ℝ} (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (hh : h ≠ 0) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2))
    (hfull_energy : ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2) :
    ∀ R : ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (fun x : ℝ => capWeight eta R x *
          |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x| ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (fun x : ℝ => capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫ x : ℝ, capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤
        (eta * F +
          Real.sqrt
            (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F) ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫ x : ℝ, capWeight eta R x *
          |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x| ^ 2) ≤ F ^ 2) := by
  let w : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) - W.1 x
  have hw : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (w s) := by
    intro s _hs
    exact ((wholeLineBUCTrajectoryExtend hT Traj s).1.continuous.comp
      (continuous_id.add continuous_const)).sub W.1.continuous
  simpa only [w] using
    capWeighted_value_rawDQ_window_hypotheses_of_fullWeightedL2
      heta hh hF hw hfull hfull_energy
end Chemotaxis.Paper1
end
end

section
open Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The square-root factor in the crude raw-DQ radius is uniformly bounded
for all steps of absolute value at most one. -/
theorem rawDQCrudeSqrtFactor_le_abs_inv_mul_one
    {eta h : ℝ} (heta : 0 ≤ eta) (habs : |h| ≤ 1) :
    Real.sqrt
        (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) ≤
      |h⁻¹| * Real.sqrt (2 * (Real.exp (2 * eta) + 1)) := by
  let A : ℝ := 2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)
  let B : ℝ := 2 * (Real.exp (2 * eta) + 1)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hexp : Real.exp (2 * eta * |h|) ≤ Real.exp (2 * eta) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hAB : A ≤ |h⁻¹| ^ 2 * B := by
    dsimp only [A, B]
    have hm := mul_le_mul_of_nonneg_left
      (add_le_add_right hexp 1) (sq_nonneg |h⁻¹|)
    nlinarith
  have hright : 0 ≤ |h⁻¹| * Real.sqrt B :=
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨hright, ?_⟩
  calc
    A ≤ |h⁻¹| ^ 2 * B := hAB
    _ = (|h⁻¹| * Real.sqrt B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB]
/-- Canonical fixed-step form of the full crude raw-DQ radius. -/
theorem rawDQCrudeRadius_le_fixedStep_form
    {eta h F : ℝ} (heta : 0 ≤ eta) (hF : 0 ≤ F)
    (habs : |h| ≤ 1) :
    eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F ≤
      eta * F + |h⁻¹| *
        (Real.sqrt (2 * (Real.exp (2 * eta) + 1)) * F) := by
  have hs := mul_le_mul_of_nonneg_right
    (rawDQCrudeSqrtFactor_le_abs_inv_mul_one heta habs) hF
  calc
    eta * F +
        Real.sqrt
          (2 * |h⁻¹| ^ 2 * (Real.exp (2 * eta * |h|) + 1)) * F ≤
      eta * F +
        (|h⁻¹| * Real.sqrt (2 * (Real.exp (2 * eta) + 1))) * F :=
      by simpa only [add_comm] using add_le_add_left hs (eta * F)
    _ = eta * F + |h⁻¹| *
        (Real.sqrt (2 * (Real.exp (2 * eta) + 1)) * F) := by ring
/-- Every canonical nonzero step `(n+1)⁻¹` has absolute value at most
one. -/
theorem canonicalRawDQStep_ne_zero_abs_le_one (n : ℕ) :
    (1 : ℝ) / (n + 1) ≠ 0 ∧ |(1 : ℝ) / (n + 1)| ≤ 1 := by
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · exact one_div_ne_zero (ne_of_gt hden)
  · rw [abs_of_pos (one_div_pos.mpr hden)]
    apply (div_le_iff₀ hden).2
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightedCoMovingRawDQBUCHistory_continuous
    {T : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    Continuous
      (capWeightedCoMovingRawDQBUCHistory hT eta R c h heta Traj W) := by
  have hpair : Continuous (fun s : ℝ =>
      (c * s, wholeLineBUCTrajectoryExtend hT Traj s)) :=
    Continuous.prodMk (continuous_const.mul continuous_id)
      (wholeLineBUCTrajectoryExtend_continuous hT Traj)
  have htrans : Continuous (fun s : ℝ =>
      wholeLineBUCTranslate (c * s)
        (wholeLineBUCTrajectoryExtend hT Traj s)) :=
    wholeLineBUCTranslate_joint_continuous.comp hpair
  have hsub : Continuous (fun s : ℝ => wholeLineBUCPointwiseSub
      (wholeLineBUCTranslate (c * s)
        (wholeLineBUCTrajectoryExtend hT Traj s)) W) := by
    rw [← continuousOn_univ]
    exact wholeLineBUCPointwiseSub_continuousOn
      htrans.continuousOn continuous_const.continuousOn
  exact (capWeightSqrtMulBUC_lipschitz eta R heta).continuous.comp
    ((wholeLineBUCRawSpatialDifferenceQuotientCLM eta h).continuous.comp hsub)
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightedCoMovingRawDQBUCHistoryIcc_continuous
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    Continuous (capWeightedCoMovingRawDQBUCHistoryIcc
      hT hr eta R c h heta Traj W) :=
  (capWeightedCoMovingRawDQBUCHistory_continuous
    hT eta R c h heta Traj W).comp
      (continuous_subtype_val.comp continuous_projIcc)
theorem capWeightedCoMovingRawDQL2ProfileIcc_coe_ae
    {T r s : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W q).1 x ^ 2) volume) :
    (((capWeightedCoMovingRawDQL2ProfileIcc
      hT hr eta R c h heta Traj W hraw2 s : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W s).1 x) :=
  wholeLineRealL2Section_coe_ae _ _ _ s
theorem capWeightedCoMovingRawDQL2ProfileIcc_energy_eq_norm_sq
    {T r s : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W q).1 x ^ 2) volume)
    (hs : s ∈ Set.Icc (0 : ℝ) r) :
    (∫ x : ℝ, capWeight eta R x *
      |rawSpatialDifferenceQuotient eta h (fun y =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W.1 y) x| ^ 2) =
      ‖capWeightedCoMovingRawDQL2ProfileIcc
        hT hr eta R c h heta Traj W hraw2 s‖ ^ 2 := by
  unfold capWeightedCoMovingRawDQL2ProfileIcc
  rw [wholeLineRealL2Section_norm_sq]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    rw [capWeightedCoMovingRawDQBUCHistoryIcc_of_mem
      hT hr eta R c h heta Traj W hs]
    change capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W.1 y) x| ^ 2 =
      (capWeightedCoMovingRawDQBUCHistory
        hT eta R c h heta Traj W s).1 x ^ 2
    rw [capWeightedCoMovingRawDQBUCHistory_apply]
    unfold capWeightedCoMovingRawDQScalar
    exact (capWeightSqrt_mul_sq_eq eta R x _).symm
theorem capWeightedCoMovingRawDQL2ProfileIcc_aestronglyMeasurable
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W q).1 x ^ 2) volume) :
    AEStronglyMeasurable (capWeightedCoMovingRawDQL2ProfileIcc
      hT hr eta R c h heta Traj W hraw2) volume := by
  exact wholeLineRealL2Section_aestronglyMeasurable_of_continuous_buc
    (capWeightedCoMovingRawDQBUCHistoryIcc_continuous
      hT hr eta R c h heta Traj W) hraw2
theorem capWeightedCoMovingRawDQL2ProfileIcc_intervalIntegrable_of_bound
    {T r B : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W q).1 x ^ 2) volume)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) r,
      ‖capWeightedCoMovingRawDQL2ProfileIcc
        hT hr eta R c h heta Traj W hraw2 s‖ ≤ B) :
    IntervalIntegrable (capWeightedCoMovingRawDQL2ProfileIcc
      hT hr eta R c h heta Traj W hraw2) volume 0 r := by
  have hconst : IntervalIntegrable (fun _ : ℝ => B) volume 0 r :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr] at hconst ⊢
  apply Integrable.mono' hconst
  · exact (capWeightedCoMovingRawDQL2ProfileIcc_aestronglyMeasurable
      hT hr eta R c h heta Traj W hraw2).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound s hs
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Canonical profiles built with two different terminal clamps have the same
norm before the smaller terminal time.  Both norms are identified with the
same physical cap energy. -/
theorem capWeightedCoMovingRawDQL2ProfileIcc_norm_eq_of_le
    {T r H s : ℝ} (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hH0 : 0 ≤ H)
    (hrH : r ≤ H) (eta R c h : ℝ) (heta0 : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2r : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr0 eta R c h heta0 Traj W q).1 x ^ 2) volume)
    (hraw2H : ∀ q, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hH0 eta R c h heta0 Traj W q).1 x ^ 2) volume)
    (hs : s ∈ Set.Icc (0 : ℝ) r) :
    ‖capWeightedCoMovingRawDQL2ProfileIcc
        hT hr0 eta R c h heta0 Traj W hraw2r s‖ =
      ‖capWeightedCoMovingRawDQL2ProfileIcc
        hT hH0 eta R c h heta0 Traj W hraw2H s‖ := by
  have hsH : s ∈ Set.Icc (0 : ℝ) H := ⟨hs.1, hs.2.trans hrH⟩
  have hrEnergy := capWeightedCoMovingRawDQL2ProfileIcc_energy_eq_norm_sq
    hT hr0 eta R c h heta0 Traj W hraw2r hs
  have hHEnergy := capWeightedCoMovingRawDQL2ProfileIcc_energy_eq_norm_sq
    hT hH0 eta R c h heta0 Traj W hraw2H hsH
  have hsq :
      ‖capWeightedCoMovingRawDQL2ProfileIcc
          hT hr0 eta R c h heta0 Traj W hraw2r s‖ ^ 2 =
        ‖capWeightedCoMovingRawDQL2ProfileIcc
          hT hH0 eta R c h heta0 Traj W hraw2H s‖ ^ 2 :=
    hrEnergy.symm.trans hHEnergy
  nlinarith [norm_nonneg (capWeightedCoMovingRawDQL2ProfileIcc
      hT hr0 eta R c h heta0 Traj W hraw2r s),
    norm_nonneg (capWeightedCoMovingRawDQL2ProfileIcc
      hT hH0 eta R c h heta0 Traj W hraw2H s)]
/-- A one-step bound written with a terminal-dependent profile can be
rewritten with any fixed history whose norms agree on the restart window. -/
theorem rawDQOneStep_bound_fixed_profile_of_norm_eq
    (p : CMParams)
    {M Brel DU eta c T h a r F : ℝ}
    (ha0 : 0 ≤ a) (har : a < r)
    (Pr PH : ℝ → WholeLineRealL2)
    (hmain :
      ‖Pr r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
        |p.χ| * (∫ s in a..r,
          rawDQFluxMajorant p M Brel DU eta c T h ‖Pr s‖ F (r - s)) +
        ∫ s in a..r,
          rawDQReactionMajorant p M DU eta c T ‖Pr s‖ F)
    (hnorm : ∀ s ∈ Set.Icc (0 : ℝ) r, ‖Pr s‖ = ‖PH s‖) :
      ‖PH r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
        |p.χ| * (∫ s in a..r,
          rawDQFluxMajorant p M Brel DU eta c T h ‖PH s‖ F (r - s)) +
        ∫ s in a..r,
          rawDQReactionMajorant p M DU eta c T ‖PH s‖ F := by
  have hr0 : 0 ≤ r := ha0.trans har.le
  have hflux :
      (∫ s in a..r,
          rawDQFluxMajorant p M Brel DU eta c T h ‖Pr s‖ F (r - s)) =
        ∫ s in a..r,
          rawDQFluxMajorant p M Brel DU eta c T h ‖PH s‖ F (r - s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with s hs
    rw [Set.uIoc_of_le har.le] at hs
    rw [hnorm s ⟨ha0.trans hs.1.le, hs.2⟩]
  have hreaction :
      (∫ s in a..r,
          rawDQReactionMajorant p M DU eta c T ‖Pr s‖ F) =
        ∫ s in a..r,
          rawDQReactionMajorant p M DU eta c T ‖PH s‖ F := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with s hs
    rw [Set.uIoc_of_le har.le] at hs
    rw [hnorm s ⟨ha0.trans hs.1.le, hs.2⟩]
  rw [← hnorm r ⟨hr0, le_rfl⟩, ← hflux, ← hreaction]
  exact hmain
@[simp] theorem wholeLineTravelingWavePopulationBUC_apply
    (p : CMParams) {c x : ℝ} {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw) :
    (wholeLineTravelingWavePopulationBUC p hTW hbound hreg).1 x = Uw x := rfl
/-- Fixed-horizon specialization for the canonical mild fixed point and
traveling wave.  The profile terminal is `H`, independently of the restart
endpoint `r`. -/
theorem capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave_fixedProfile
    (p : CMParams)
    {M T Brel DU eta R c h a r H X0 F D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hh : h ≠ 0) (habs : |h| ≤ 1)
    (ha : 0 < a) (har : a < r) (hrH : r ≤ H) (hHT : H ≤ T)
    (hX0 : 0 ≤ X0) (hF : 0 ≤ F)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 (r - a))
    (hbase : ∀ x, |(Uw (x + h) - Uw x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(Uw (x + h) - Uw x) / h| ≤
        Brel * (theta * Uw (x + h) + (1 - theta) * Uw x))
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) H, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) H, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) H,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2) ≤ X0 ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) H,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let W := wholeLineTravelingWavePopulationBUC p hTW hbound hreg
    let hH0 : 0 ≤ H := ha.le.trans (har.le.trans hrH)
    let hraw' : ∀ s ∈ Set.Icc (0 : ℝ) H, Integrable (fun x : ℝ =>
        capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) volume := by
      intro s hs
      exact hraw s hs
    let hP2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
      hT hH0 eta R c h heta0 Traj W hraw'
    let P := capWeightedCoMovingRawDQL2ProfileIcc
      hT hH0 eta R c h heta0 Traj W hP2
    ‖P r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
      |p.χ| * (∫ s in a..r,
        rawDQFluxMajorant p M Brel DU eta c T h ‖P s‖ F (r - s)) +
      ∫ s in a..r,
        rawDQReactionMajorant p M DU eta c T ‖P s‖ F := by
  dsimp only
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let W := wholeLineTravelingWavePopulationBUC p hTW hbound hreg
  have hr0 : 0 ≤ r := ha.le.trans har.le
  have hH0 : 0 ≤ H := hr0.trans hrH
  have hrT : r ≤ T := hrH.trans hHT
  have toH : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) r →
      s ∈ Set.Icc (0 : ℝ) H := by
    intro s hs
    exact ⟨hs.1, hs.2.trans hrH⟩
  have hvalueR : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) := by
    intro s hs
    exact hvalue s (toH hs)
  have hrawR : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2) := by
    intro s hs
    exact hraw s (toH hs)
  have hrawEnergyR : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2) ≤ X0 ^ 2 := by
    intro s hs
    exact hraw_energy s (toH hs)
  have hvalueEnergyR : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2 := by
    intro s hs
    exact hvalue_energy s (toH hs)
  let hrawR' : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x : ℝ =>
      capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
            W.1 y) x| ^ 2) volume := by
    intro s hs
    simpa only [Traj, W, rawSpatialDifferenceQuotient,
      wholeLineTravelingWavePopulationBUC_apply] using hrawR s hs
  let hPR2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
    hT hr0 eta R c h heta0 Traj W hrawR'
  let Pr := capWeightedCoMovingRawDQL2ProfileIcc
    hT hr0 eta R c h heta0 Traj W hPR2
  let hrawH' : ∀ s ∈ Set.Icc (0 : ℝ) H, Integrable (fun x : ℝ =>
      capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
            W.1 y) x| ^ 2) volume := by
    intro s hs
    simpa only [Traj, W, rawSpatialDifferenceQuotient,
      wholeLineTravelingWavePopulationBUC_apply] using hraw s hs
  let hPH2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
    hT hH0 eta R c h heta0 Traj W hrawH'
  let PH := capWeightedCoMovingRawDQL2ProfileIcc
    hT hH0 eta R c h heta0 Traj W hPH2
  have hmain :
      ‖Pr r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
        |p.χ| * (∫ s in a..r,
          rawDQFluxMajorant p M Brel DU eta c T h ‖Pr s‖ F (r - s)) +
        ∫ s in a..r,
          rawDQReactionMajorant p M DU eta c T ‖Pr s‖ F := by
    exact capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave
      p hM hT hBrel hDU heta0 heta1 hh habs ha har hrT hX0 hF u₀ hsmall
        hstrip hTW hbound hreg hMChi hD hFD hB hUd hUdd hUddcont hflux
        hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int hbase
        hrelative hvalueR hrawR hrawEnergyR hvalueEnergyR
  have hnorm : ∀ s ∈ Set.Icc (0 : ℝ) r, ‖Pr s‖ = ‖PH s‖ := by
    intro s hs
    exact capWeightedCoMovingRawDQL2ProfileIcc_norm_eq_of_le
      hT hr0 hH0 hrH eta R c h heta0 Traj W hPR2 hPH2 hs
  exact rawDQOneStep_bound_fixed_profile_of_norm_eq
    p ha.le har Pr PH hmain hnorm
/-- Common-horizon fixed-point/wave estimate with the wave quotient bounds
produced from a logarithmic derivative.  This is the direct input for a
single Volterra history on `[0,H]`. -/
theorem capWeightedRawDQ_norm_le_restart_fixedPoint_wave_of_logDerivative_fixedProfile
    (p : CMParams)
    {M T Blog eta R c h a r H X0 F D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBlog : 0 ≤ Blog)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hh : h ≠ 0) (habs : |h| ≤ 1)
    (ha : 0 < a) (har : a < r) (hrH : r ≤ H) (hHT : H ≤ T)
    (hX0 : 0 ≤ X0) (hF : 0 ≤ F)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 (r - a))
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) H, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) H, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) H,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2) ≤ X0 ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) H,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) :
    let Brel := Blog * Real.exp (2 * Blog)
    let DU := Brel * M
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let W := wholeLineTravelingWavePopulationBUC p hTW hbound hreg
    let hH0 : 0 ≤ H := ha.le.trans (har.le.trans hrH)
    let hraw' : ∀ s ∈ Set.Icc (0 : ℝ) H, Integrable (fun x : ℝ =>
        capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) volume := by
      intro s hs
      exact hraw s hs
    let hP2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
      hT hH0 eta R c h heta0 Traj W hraw'
    let P := capWeightedCoMovingRawDQL2ProfileIcc
      hT hH0 eta R c h heta0 Traj W hP2
    ‖P r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
      |p.χ| * (∫ s in a..r,
        rawDQFluxMajorant p M Brel DU eta c T h ‖P s‖ F (r - s)) +
      ∫ s in a..r,
        rawDQReactionMajorant p M DU eta c T ‖P s‖ F := by
  dsimp only
  let Brel : ℝ := Blog * Real.exp (2 * Blog)
  let DU : ℝ := Brel * M
  have hBrel : 0 ≤ Brel := by
    dsimp only [Brel]
    exact mul_nonneg hBlog (Real.exp_nonneg _)
  have hDU : 0 ≤ DU := by
    dsimp only [DU]
    exact mul_nonneg hBrel hM
  have hUdiff : Differentiable ℝ Uw := fun x => hreg.U_diff x
  have hUle : ∀ x, Uw x ≤ M := by
    intro x
    exact (hbound.le_MChi x).trans hMChi
  have hbase : ∀ x, |(Uw (x + h) - Uw x) / h| ≤ DU := by
    have hq := profile_spatialDifferenceQuotient_le_of_logDerivative_bound
      hBlog hbound.pos hUle hUdiff hlog hh habs
    simpa only [spatialDifferenceQuotient, DU, Brel, mul_assoc] using hq
  have hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(Uw (x + h) - Uw x) / h| ≤
        Brel * (theta * Uw (x + h) + (1 - theta) * Uw x) := by
    have hq := profile_shift_quotient_le_convex_uniform_of_logDerivative_bound
      hBlog hbound.pos hUdiff hlog hh habs
    simpa only [Brel] using hq
  exact capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave_fixedProfile
    p hM hT hBrel hDU heta0 heta1 hh habs ha har hrH hHT hX0 hF u₀
      hsmall hstrip hTW hbound hreg hMChi hD hFD hB hUd hUdd hUddcont
      hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
      hbase hrelative hvalue hraw hraw_energy hvalue_energy
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem rawDQHenryA0_nonneg
    {eta c T F : ℝ} (_heta : 0 ≤ eta) (hF : 0 ≤ F) :
    0 ≤ rawDQHenryA0 eta c T F := by
  simp only [rawDQHenryA0, capMildGrowthBound]
  positivity
theorem rawDQHenryA1_nonneg
    {eta c T F : ℝ} (heta : 0 ≤ eta) (hF : 0 ≤ F) :
    0 ≤ rawDQHenryA1 eta c T F := by
  simp only [rawDQHenryA1, capMildGrowthBound]
  positivity
theorem rawDQHenryC0_nonneg
    (p : CMParams) {M eta c T : ℝ} (heta : 0 ≤ eta) :
    0 ≤ rawDQHenryC0 p M eta c T := by
  simp only [rawDQHenryC0, capMildGrowthBound]
  positivity
theorem rawDQHenryC1_nonneg
    (p : CMParams) {M eta c T : ℝ} (_heta : 0 ≤ eta) :
    0 ≤ rawDQHenryC1 p M eta c T := by
  simp only [rawDQHenryC1, capMildGrowthBound]
  positivity
theorem rawDQHenryD0_nonneg
    (p : CMParams) {M Brel DU eta c T : ℝ} (heta : 0 ≤ eta) :
    0 ≤ rawDQHenryD0 p M Brel DU eta c T := by
  simp only [rawDQHenryD0, capMildGrowthBound]
  positivity
theorem rawDQHenryD1_nonneg
    (p : CMParams) {M Brel DU eta c T : ℝ} (_heta : 0 ≤ eta) :
    0 ≤ rawDQHenryD1 p M Brel DU eta c T := by
  simp only [rawDQHenryD1, capMildGrowthBound]
  positivity
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) {ι : Type*}
    {M T a b Blog eta c F D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hbT : b ≤ T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (hF : 0 ≤ F)
    (datum : ι → WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ i, ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hfull : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ tau ∈ Set.Icc a b, ∀ N n : ℕ,
      ∃ Z : WholeLineRealL2,
        ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
          capWeightSqrt eta (N : ℝ) x *
            rawSpatialDifferenceQuotient eta ((1 : ℝ) / (n + 1))
              (fun y =>
                (wholeLineBUCTrajectoryExtend hT
                  (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall)
                    tau).1 (y + c * tau) - Uw y) x) ∧
        ‖Z‖ ≤ C := by
  let W := wholeLineTravelingWavePopulationBUC p hTW hbound hreg
  let Brel : ℝ := Blog * Real.exp (2 * Blog)
  let DU : ℝ := Brel * M
  let A0 : ℝ := rawDQHenryA0 eta c T F
  let A1 : ℝ := rawDQHenryA1 eta c T F
  let C0 : ℝ := rawDQHenryC0 p M eta c T
  let C1 : ℝ := rawDQHenryC1 p M eta c T
  let D0 : ℝ := rawDQHenryD0 p M Brel DU eta c T
  let D1 : ℝ := rawDQHenryD1 p M Brel DU eta c T
  have hA0 : 0 ≤ A0 := rawDQHenryA0_nonneg heta.le hF
  have hA1 : 0 ≤ A1 := rawDQHenryA1_nonneg heta.le hF
  have hC0 : 0 ≤ C0 := rawDQHenryC0_nonneg p heta.le
  have hC1 : 0 ≤ C1 := rawDQHenryC1_nonneg p heta.le
  have hD0 : 0 ≤ D0 := rawDQHenryD0_nonneg p heta.le
  have hD1 : 0 ≤ D1 := rawDQHenryD1_nonneg p heta.le
  have haHalf : 0 < a / 2 := by linarith
  obtain ⟨H, hH, hHa, hHenry⟩ :=
    exists_pos_le_henryProfileMass_lt_one haHalf hC0 hC1
  let Q : ℝ :=
    ((A0 + A1 + F * (D0 * H + 2 * D1 * Real.sqrt H)) *
      (1 + Real.sqrt H)) /
      (1 - (2 * C0 * H + Real.pi * C1 * Real.sqrt H))
  let C : ℝ := Q / Real.sqrt H
  have hden : 0 < 1 -
      (2 * C0 * H + Real.pi * C1 * Real.sqrt H) := by linarith
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact div_nonneg
      (mul_nonneg
        (add_nonneg (add_nonneg hA0 hA1)
          (mul_nonneg hF
            (add_nonneg (mul_nonneg hD0 hH.le)
              (mul_nonneg (mul_nonneg (by norm_num) hD1)
                (Real.sqrt_nonneg _)))))
        (add_nonneg zero_le_one (Real.sqrt_nonneg _))) hden.le
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact div_nonneg hQ (Real.sqrt_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro i
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall
  intro tau htau N n
  have htau0 : 0 < tau := ha.trans_le htau.1
  have htauT : tau ≤ T := htau.2.trans hbT
  have hHtau : H ≤ tau / 2 :=
    hHa.trans (div_le_div_of_nonneg_right htau.1 zero_le_two)
  let delta : ℝ := (1 : ℝ) / (n + 1)
  obtain ⟨hdelta, habs⟩ := canonicalRawDQStep_ne_zero_abs_le_one n
  have hdelta' : delta ≠ 0 := by simpa only [delta] using hdelta
  have habs' : |delta| ≤ 1 := by simpa only [delta] using habs
  let X : ℝ := eta * F +
    Real.sqrt
      (2 * |delta⁻¹| ^ 2 * (Real.exp (2 * eta * |delta|) + 1)) * F
  have hX : 0 ≤ X := by
    dsimp only [X]
    exact add_nonneg (mul_nonneg heta.le hF)
      (mul_nonneg (Real.sqrt_nonneg _) hF)
  have hfullW : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2 := by
    intro s hs
    simpa only [Traj, W, wholeLineTravelingWavePopulationBUC_apply] using
      hfull i s hs
  have hinputsT :=
    capWeighted_coMoving_value_rawDQ_window_hypotheses_of_fullWeightedL2
      hT heta.le hdelta' hF Traj W (fun s hs => (hfullW s hs).1)
        (fun s hs => (hfullW s hs).2) (N : ℝ)
  have htauNonneg : 0 ≤ tau := htau0.le
  have hvalue : ∀ s ∈ Set.Icc (0 : ℝ) tau, Integrable (fun x =>
      capWeight eta (N : ℝ) x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          Uw x| ^ 2) := by
    intro s hs
    simpa only [W, wholeLineTravelingWavePopulationBUC_apply] using
      hinputsT.1 s ⟨hs.1, hs.2.trans htauT⟩
  have hraw : ∀ s ∈ Set.Icc (0 : ℝ) tau, Integrable (fun x =>
      capWeight eta (N : ℝ) x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1
              (x + c * s) - Uw x) +
          spatialDifferenceQuotient delta (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              Uw y) x| ^ 2) := by
    intro s hs
    simpa only [rawSpatialDifferenceQuotient, W,
      wholeLineTravelingWavePopulationBUC_apply] using
      hinputsT.2.1 s ⟨hs.1, hs.2.trans htauT⟩
  have hrawEnergy : ∀ s ∈ Set.Icc (0 : ℝ) tau,
      (∫ x : ℝ, capWeight eta (N : ℝ) x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1
              (x + c * s) - Uw x) +
          spatialDifferenceQuotient delta (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              Uw y) x| ^ 2) ≤ X ^ 2 := by
    intro s hs
    simpa only [X, rawSpatialDifferenceQuotient, W,
      wholeLineTravelingWavePopulationBUC_apply] using
      hinputsT.2.2.1 s ⟨hs.1, hs.2.trans htauT⟩
  have hvalueEnergy : ∀ s ∈ Set.Icc (0 : ℝ) tau,
      (∫ x : ℝ, capWeight eta (N : ℝ) x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          Uw x| ^ 2) ≤ F ^ 2 := by
    intro s hs
    simpa only [W, wholeLineTravelingWavePopulationBUC_apply] using
      hinputsT.2.2.2 s ⟨hs.1, hs.2.trans htauT⟩
  let hraw' : ∀ s ∈ Set.Icc (0 : ℝ) tau, Integrable (fun x : ℝ =>
      capWeight eta (N : ℝ) x *
        |rawSpatialDifferenceQuotient eta delta (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
            W.1 y) x| ^ 2) volume := by
    intro s hs
    simpa only [rawSpatialDifferenceQuotient, W,
      wholeLineTravelingWavePopulationBUC_apply] using hraw s hs
  let hP2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
    hT htauNonneg eta (N : ℝ) c delta heta.le Traj W hraw'
  let P := capWeightedCoMovingRawDQL2ProfileIcc
    hT htauNonneg eta (N : ℝ) c delta heta.le Traj W hP2
  have hPbound : ∀ s ∈ Set.Icc (0 : ℝ) tau, ‖P s‖ ≤ X := by
    intro s hs
    have heq := capWeightedCoMovingRawDQL2ProfileIcc_energy_eq_norm_sq
      hT htauNonneg eta (N : ℝ) c delta heta.le Traj W hP2 hs
    have hle := hrawEnergy s hs
    simp only [rawSpatialDifferenceQuotient, W,
      wholeLineTravelingWavePopulationBUC_apply] at heq
    nlinarith [heq, hle, norm_nonneg (P s)]
  have hPint : IntervalIntegrable P volume 0 tau :=
    capWeightedCoMovingRawDQL2ProfileIcc_intervalIntegrable_of_bound
      hT htauNonneg eta (N : ℝ) c delta heta.le Traj W hP2 hPbound
  have hrestart : ∀ a' r : ℝ, 0 < a' → a' < r → r ≤ tau →
      ‖P r‖ ≤
        A0 * (r - a') ^ (-(1 / 2 : ℝ)) + A1 +
          F * (D0 * (r - a') + 2 * D1 * Real.sqrt (r - a')) +
          ∫ s in a'..r,
            (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * ‖P s‖ := by
    intro a' r ha' har hrt
    have hstep :=
      capWeightedRawDQ_norm_le_restart_fixedPoint_wave_of_logDerivative_fixedProfile
        p hM hT hBlog heta.le heta_one hdelta' habs' ha' har hrt htauT
          hX hF (datum i) hsmall (hstrip i) hTW hbound hreg hMChi hlog hD hFD hB
          hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
          hreact_cont (fun x => hgrad_int (r - a') (sub_pos.mpr har) x)
          hvalue hraw hrawEnergy hvalueEnergy
    have hstep' :
        ‖P r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a') F +
          |p.χ| * (∫ s in a'..r,
            rawDQFluxMajorant p M Brel DU eta c T delta
              ‖P s‖ F (r - s)) +
          ∫ s in a'..r,
            rawDQReactionMajorant p M DU eta c T ‖P s‖ F := by
      simpa only [Brel, DU, Traj, W, hraw', hP2, P] using hstep
    have hseg : IntervalIntegrable P volume a' r := by
      apply hPint.mono_set
      rw [Set.uIcc_of_le har.le, Set.uIcc_of_le htau0.le]
      exact Set.Icc_subset_Icc ha'.le hrt
    have hxint : IntervalIntegrable
        (fun q : ℝ => ‖P (a' + q)‖) volume 0 (r - a') := by
      exact wholeLineRealL2_norm_restart_intervalIntegrable
        (P := P) (a := a') (q := r - a') (by
          simpa only [show a' + (r - a') = r by ring] using hseg)
    have hxb : ∀ q ∈ Set.Icc (0 : ℝ) (r - a'),
        |‖P (a' + q)‖| ≤ X := by
      intro q hq
      rw [abs_of_nonneg (norm_nonneg _)]
      apply hPbound
      constructor
      · exact ha'.le.trans (le_add_of_nonneg_right hq.1)
      · calc
          a' + q ≤ a' + (r - a') := by
            simpa only [add_comm] using add_le_add_left hq.2 a'
          _ = r := by ring
          _ ≤ tau := hrt
    have hconv : IntervalIntegrable
        (fun q : ℝ => (r - a' - q) ^ (-(1 / 2 : ℝ)) *
          ‖P (a' + q)‖) volume 0 (r - a') :=
      intervalIntegrable_invSqrt_sub_mul_of_abs_le
        (sub_pos.mpr har) hX hxint hxb
    have hstep'' :
        ‖P (a' + (r - a'))‖ ≤
          rawDQHomogeneousMajorant eta c T (r - a') F +
            |p.χ| * (∫ s in a'..a' + (r - a'),
              rawDQFluxMajorant p M Brel DU eta c T delta
                ‖P s‖ F (a' + (r - a') - s)) +
            ∫ s in a'..a' + (r - a'),
              rawDQReactionMajorant p M DU eta c T ‖P s‖ F := by
      simpa only [show a' + (r - a') = r by ring] using hstep'
    have hs := rawDQPDE_majorants_le_henry_restart
      (x := fun s => ‖P s‖) (M := M) (Brel := Brel) (DU := DU)
      (eta := eta) (c := c) (T := T) (h := delta) (a := a')
      p (sub_pos.mpr har) heta.le habs' hF hxint hconv hstep''
    have hint := intervalIntegral_restart_invSqrtKernel_eq
      a' (r - a') C0 C1 (fun s => ‖P s‖)
    have hint' :
        (∫ s in a'..r,
          (C0 + C1 * (r - s) ^ (-(1 / 2 : ℝ))) * ‖P s‖) =
        ∫ q in (0 : ℝ)..r - a',
          (C0 + C1 * (r - a' - q) ^ (-(1 / 2 : ℝ))) *
            ‖P (a' + q)‖ := by
      simpa only [show a' + (r - a') = r by ring,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using hint
    rw [← hint'] at hs
    simpa only [A0, A1, C0, C1, D0, D1,
      show a' + (r - a') = r by ring] using hs
  have hXcrude : X ≤ eta * F + |delta⁻¹| *
      (Real.sqrt (2 * (Real.exp (2 * eta) + 1)) * F) :=
    rawDQCrudeRadius_le_fixedStep_form heta.le hF habs'
  have hscaled := target_norm_bound_of_restart_henry_on_fixed_window
    htau0 hH hHtau hA0 hA1 hF hD0 hD1 hC0 hC1 hX
      (mul_nonneg heta.le hF)
      (mul_nonneg (Real.sqrt_nonneg _) hF) hdelta'
      P hPint hPbound hXcrude hHenry hrestart
  have hnorm : ‖P tau‖ ≤ C := by
    have hd := norm_le_div_sqrt_of_sqrt_mul_norm_le hH hscaled
    simpa only [Q, C] using hd
  refine ⟨P tau, ?_, hnorm⟩
  have hcoe := capWeightedCoMovingRawDQL2ProfileIcc_coe_ae
    (s := tau) hT htauNonneg eta (N : ℝ) c delta heta.le Traj W hP2
  rw [capWeightedCoMovingRawDQBUCHistoryIcc_of_mem
    hT htauNonneg eta (N : ℝ) c delta heta.le Traj W
    (show tau ∈ Set.Icc (0 : ℝ) tau from ⟨htau0.le, le_rfl⟩)] at hcoe
  simpa only [P, delta, capWeightedCoMovingRawDQBUCHistory_apply,
    capWeightedCoMovingRawDQScalar, Traj, W,
    wholeLineTravelingWavePopulationBUC_apply] using hcoe
