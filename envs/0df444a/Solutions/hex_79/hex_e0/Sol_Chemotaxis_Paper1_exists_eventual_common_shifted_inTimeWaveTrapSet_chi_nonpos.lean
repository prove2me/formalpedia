-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_eventual_common_shifted_inTimeWaveTrapSet_chi_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:40:09.523704+00:00
-- url     : https://prove2.me/submissions/79db11d2-362f-4e6d-bfd1-de651c611776

import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Definitions.hex_dd.hex_11.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalH0
import Definitions.hex_14.hex_76.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradient
import Definitions.hex_b4.hex_71.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientGlobal
import Definitions.hex_2e.hex_f5.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySlice
import Mathlib
import Theorems.hex_61.hex_28.Thm_Chemotaxis_Paper1_bounded_solution_unique_of_iteratedDeriv_two_eq
import Theorems.hex_bb.hex_c3.Thm_Chemotaxis_Paper1_exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
import Theorems.hex_70.hex_af.Thm_Chemotaxis_Paper1_exists_common_uniform_window_rawDQ_representatives_mildFixedPoint_wave_family
import Theorems.hex_57.hex_01.Thm_Chemotaxis_Paper1_wholeLineTranslatedProfileTrajectoryFrom_isFixedPt

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real
noncomputable section
theorem heatSemigroup_add {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    heatSemigroup t (fun y => f y + g y) x =
    heatSemigroup t f x + heatSemigroup t g x := by
  simpa [heatSemigroup, mul_add] using MeasureTheory.integral_add hf hg
theorem modifiedSemigroup_add {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    modifiedSemigroup t (fun y => f y + g y) x =
    modifiedSemigroup t f x + modifiedSemigroup t g x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_add x hf hg]
  ring
theorem modifiedSemigroup_add_bounded {f g : ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_bound : ∀ x, |f x| ≤ Mf) (hg_bound : ∀ x, |g x| ≤ Mg)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t (fun y => f y + g y) x =
      modifiedSemigroup t f x + modifiedSemigroup t g x := by
  intro x
  exact modifiedSemigroup_add x
    (heatKernel_mul_bounded_integrable ht x hf_bound hf_meas)
    (heatKernel_mul_bounded_integrable ht x hg_bound hg_meas)
theorem modifiedSemigroup_const_mul (a : ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    modifiedSemigroup t (fun y => a * f y) x =
    a * modifiedSemigroup t f x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_const_mul]
  ring
theorem heatSemigroup_sub {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    heatSemigroup t (fun y => f y - g y) x =
    heatSemigroup t f x - heatSemigroup t g x := by
  simpa [heatSemigroup, mul_sub] using MeasureTheory.integral_sub hf hg
theorem modifiedSemigroup_sub {f g : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hf : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * f y))
    (hg : MeasureTheory.Integrable (fun y => heatKernel t (x - y) * g y)) :
    modifiedSemigroup t (fun y => f y - g y) x =
    modifiedSemigroup t f x - modifiedSemigroup t g x := by
  unfold modifiedSemigroup
  rw [heatSemigroup_sub x hf hg]
  ring
theorem modifiedSemigroup_sub_bounded {f g : ℝ → ℝ} {Mf Mg t : ℝ}
    (hf_bound : ∀ x, |f x| ≤ Mf) (hg_bound : ∀ x, |g x| ≤ Mg)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (ht : 0 < t) :
    ∀ x, modifiedSemigroup t (fun y => f y - g y) x =
      modifiedSemigroup t f x - modifiedSemigroup t g x := by
  intro x
  exact modifiedSemigroup_sub x
    (heatKernel_mul_bounded_integrable ht x hf_bound hf_meas)
    (heatKernel_mul_bounded_integrable ht x hg_bound hg_meas)
end
end Chemotaxis.PDE
end

section
open MeasureTheory Set intervalIntegral
open scoped ENNReal Interval
noncomputable section
namespace Chemotaxis.GagliardoNirenberg
open Real
/-- Cauchy-Schwarz for interval integrals, squared form. -/
theorem sq_integral_abs_mul_le
    {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ}
    (hf_sq : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hg_sq : IntervalIntegrable (fun y => g y ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun y => |f y * g y|) volume 0 L) :
    (∫ y in (0 : ℝ)..L, |f y * g y|) ^ 2 ≤
      (∫ y in (0 : ℝ)..L, f y ^ 2) * (∫ y in (0 : ℝ)..L, g y ^ 2) := by
  set A := ∫ y in (0 : ℝ)..L, f y ^ 2 with hA_def
  set B := ∫ y in (0 : ℝ)..L, |f y * g y| with hB_def
  set C := ∫ y in (0 : ℝ)..L, g y ^ 2 with hC_def
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun u _ => abs_nonneg _)
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  -- Discriminant trick: 0 <= ∫(|f| - t|g|)^2 = A - 2tB + t^2C.
  suffices hdisc : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C by
    by_cases hC_pos : 0 < C
    · have h := hdisc (B / C)
      nlinarith [sq_nonneg (B - B / C * C), div_mul_cancel₀ B (ne_of_gt hC_pos)]
    · have hC0 : C = 0 := le_antisymm (not_lt.mp hC_pos) hC_nn
      rw [hC0, mul_zero]
      suffices hB0 : B = 0 by rw [hB0]; simp
      by_contra hBne
      have hBp : 0 < B := hB_nn.lt_of_ne' hBne
      have h := hdisc ((A + 1) / (2 * B))
      have h2B_ne : (2 : ℝ) * B ≠ 0 := by positivity
      nlinarith [div_mul_cancel₀ (A + 1) h2B_ne]
  intro t
  have heq : ∀ y, (|f y| - t * |g y|) ^ 2 =
      f y ^ 2 - 2 * t * (|f y| * |g y|) + t ^ 2 * g y ^ 2 := by
    intro y
    nlinarith [sq_abs (f y), sq_abs (g y), sq_nonneg (|f y| - t * |g y|)]
  have habs_eq : ∀ y, |f y| * |g y| = |f y * g y| := fun y => (abs_mul _ _).symm
  have h_integrand_eq : ∀ y,
      (|f y| - t * |g y|) ^ 2 =
        f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2) := by
    intro y
    rw [heq, habs_eq]
    ring
  have h_int_sq : IntervalIntegrable (fun y => (|f y| - t * |g y|) ^ 2) volume 0 L :=
    (hf_sq.add ((hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2)))).congr
      (fun y _ => (h_integrand_eq y).symm)
  have h_nn : (0 : ℝ) ≤ ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg (|f u| - t * |g u|))
  have h_val : ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 =
      A - 2 * t * B + t ^ 2 * C := by
    have hcongr : ∫ y in (0 : ℝ)..L, (|f y| - t * |g y|) ^ 2 =
        ∫ y in (0 : ℝ)..L,
          (f y ^ 2 + (-(2 * t) * |f y * g y| + t ^ 2 * g y ^ 2)) :=
      intervalIntegral.integral_congr (fun y _ => h_integrand_eq y)
    rw [hcongr, intervalIntegral.integral_add hf_sq
      ((hfg.const_mul (-(2 * t))).add (hg_sq.const_mul (t ^ 2))),
      intervalIntegral.integral_add (hfg.const_mul (-(2 * t))) (hg_sq.const_mul (t ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  linarith
/-- Cauchy-Schwarz for interval integrals in square-root form. -/
theorem integral_abs_mul_le_sqrt
    {L : ℝ} (hL : 0 < L)
    {f g : ℝ → ℝ}
    (hf_sq : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hg_sq : IntervalIntegrable (fun y => g y ^ 2) volume 0 L)
    (hfg : IntervalIntegrable (fun y => |f y * g y|) volume 0 L) :
    ∫ y in (0 : ℝ)..L, |f y * g y| ≤
      sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
        sqrt (∫ y in (0 : ℝ)..L, g y ^ 2) := by
  set B := ∫ y in (0 : ℝ)..L, |f y * g y|
  set R := sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
    sqrt (∫ y in (0 : ℝ)..L, g y ^ 2)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun u _ => abs_nonneg _)
  have hR_nn : 0 ≤ R := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hsq := sq_integral_abs_mul_le hL hf_sq hg_sq hfg
  have hR_sq : R ^ 2 =
      (∫ y in (0 : ℝ)..L, f y ^ 2) * (∫ y in (0 : ℝ)..L, g y ^ 2) := by
    simp only [R, mul_pow,
      sq_sqrt (intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _))]
  have : B ^ 2 ≤ R ^ 2 := by linarith
  exact le_of_sq_le_sq this hR_nn
theorem agmon_inequality_interval
    {L : ℝ} (hL : 0 < L)
    {f f' : ℝ → ℝ}
    (_hf_cont : ContinuousOn f (Icc 0 L))
    (hf_deriv : ∀ x ∈ Icc 0 L, HasDerivAt f (f' x) x)
    (_hf'_int : IntervalIntegrable f' volume 0 L)
    (hf_sq_int : IntervalIntegrable (fun y => f y ^ 2) volume 0 L)
    (hf'_sq_int : IntervalIntegrable (fun y => f' y ^ 2) volume 0 L)
    (hff'_int : IntervalIntegrable (fun y => f y * f' y) volume 0 L)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    f x ^ 2 ≤ (2 / L) * (∫ y in (0 : ℝ)..L, f y ^ 2) +
      2 * sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) *
        sqrt (∫ y in (0 : ℝ)..L, f' y ^ 2) := by
  set If2 := ∫ y in (0 : ℝ)..L, f y ^ 2 with hIf2_def
  set If'2 := ∫ y in (0 : ℝ)..L, f' y ^ 2 with hIf'2_def
  have hIf2_nn : 0 ≤ If2 := intervalIntegral.integral_nonneg hL.le (fun u _ => sq_nonneg _)
  have hfsq_deriv : ∀ s ∈ Icc 0 L,
      HasDerivAt (fun t => f t ^ 2) (2 * f s * f' s) s := by
    intro s hs
    have h := HasDerivAt.fun_pow (hf_deriv s hs) 2
    simp only [Nat.cast_ofNat] at h
    convert h using 1 <;> (try rfl)
    ring
  have h2ff'_int : IntervalIntegrable (fun s => 2 * f s * f' s) volume 0 L :=
    (hff'_int.const_mul 2).congr (fun s _ => by ring)
  have habs_ff' : IntervalIntegrable (fun y => |f y * f' y|) volume 0 L := by
    have := hff'_int.norm
    simp only [Real.norm_eq_abs] at this
    exact this
  have hftc : ∀ y₀ ∈ Icc (0 : ℝ) L,
      ∫ s in y₀..x, (2 * f s * f' s) = f x ^ 2 - f y₀ ^ 2 := by
    intro y₀ hy₀
    have hsub : uIcc y₀ x ⊆ Icc 0 L := uIcc_subset_Icc hy₀ hx
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hfsq_deriv s (hsub hs))
      (h2ff'_int.mono (uIcc_subset_uIcc (Icc_subset_uIcc hy₀) (Icc_subset_uIcc hx))
        le_rfl)
  set Iff' := ∫ y in (0 : ℝ)..L, |f y * f' y|
  have hpointwise : ∀ y₀ ∈ Icc (0 : ℝ) L, f x ^ 2 ≤ f y₀ ^ 2 + 2 * Iff' := by
    intro y₀ hy₀
    have hftc_eq := hftc y₀ hy₀
    try simp only at hftc_eq
    have : f x ^ 2 = f y₀ ^ 2 + ∫ s in y₀..x, (2 * f s * f' s) := by
      linarith
    rw [this]
    suffices ∫ s in y₀..x, (2 * f s * f' s) ≤ 2 * Iff' by linarith
    calc ∫ s in y₀..x, (2 * f s * f' s)
        ≤ |∫ s in y₀..x, (2 * f s * f' s)| := le_abs_self _
      _ ≤ 2 * Iff' := by
        have habs_eq : (fun s => |2 * f s * f' s|) = fun s => 2 * |f s * f' s| := by
          funext s
          rw [show (2 : ℝ) * f s * f' s = 2 * (f s * f' s) from by ring,
            abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        have h_full_eq : ∫ s in (0 : ℝ)..L, |2 * f s * f' s| = 2 * Iff' := by
          simp_rw [habs_eq]
          exact intervalIntegral.integral_const_mul 2 _
        have h_abs_int : IntervalIntegrable (fun s => |2 * f s * f' s|) volume 0 L := by
          simp_rw [habs_eq]
          exact habs_ff'.const_mul 2
        rcases le_or_gt y₀ x with hle | hgt
        · calc |∫ s in y₀..x, (2 * f s * f' s)|
              ≤ ∫ s in y₀..x, |2 * f s * f' s| :=
                intervalIntegral.abs_integral_le_integral_abs hle
            _ ≤ ∫ s in (0 : ℝ)..L, |2 * f s * f' s| :=
                intervalIntegral.integral_mono_interval hy₀.1 hle hx.2
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
            _ = 2 * Iff' := h_full_eq
        · rw [intervalIntegral.integral_symm, abs_neg]
          calc |∫ s in x..y₀, (2 * f s * f' s)|
              ≤ ∫ s in x..y₀, |2 * f s * f' s| :=
                intervalIntegral.abs_integral_le_integral_abs hgt.le
            _ ≤ ∫ s in (0 : ℝ)..L, |2 * f s * f' s| :=
                intervalIntegral.integral_mono_interval hx.1 hgt.le hy₀.2
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
            _ = 2 * Iff' := h_full_eq
  have havg : L * f x ^ 2 ≤ If2 + L * (2 * Iff') := by
    have hint_le : ∫ _ in (0 : ℝ)..L, f x ^ 2 ≤
        ∫ y in (0 : ℝ)..L, (f y ^ 2 + 2 * Iff') :=
      intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        (hf_sq_int.add intervalIntegrable_const) (fun y hy => hpointwise y hy)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint_le
    rw [intervalIntegral.integral_add hf_sq_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint_le
    linarith
  have hcs : Iff' ≤ sqrt If2 * sqrt If'2 :=
    integral_abs_mul_le_sqrt hL hf_sq_int hf'_sq_int habs_ff'
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hL]
  nlinarith [hcs]
end Chemotaxis.GagliardoNirenberg
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem IsBddFun.shift
    {u : ℝ → ℝ} (hu : IsBddFun u) (a : ℝ) :
    IsBddFun (fun x => u (x + a)) := by
  rcases hu with ⟨M, hM⟩
  exact ⟨M, fun x => hM (x + a)⟩
theorem IsCUnifBdd.shift
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (a : ℝ) :
    IsCUnifBdd (fun x => u (x + a)) := by
  constructor
  · exact hu.1.comp (continuous_id.add continuous_const)
  · exact IsBddFun.shift hu.2 a
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem HasWaveUpperTailBound.le_exp {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (x : ℝ) :
    U x ≤ Real.exp (-(kappa c) * x) :=
  le_trans (h x).2 (min_le_right _ _)
theorem HasWaveUpperTailBound.isBddFun
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) :
    IsBddFun U := by
  refine ⟨MChi p, ?_⟩
  intro x
  rw [abs_of_nonneg (h.pos x).le]
  exact h.le_MChi x
theorem HasWaveUpperTailBound.isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  ⟨hU_cont, h.isBddFun⟩
theorem HasWaveUpperTailBound.inWaveTrapSet
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU : IsCUnifBdd U) :
    InWaveTrapSet (kappa c) (MChi p) U := by
  refine ⟨hU, ?_⟩
  intro x
  exact ⟨(h.pos x).le, by simpa [upperBarrier] using (h x).2⟩
theorem Lemma_5_1_signal_bound_for_frozenElliptic
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ := by
  intro x
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have htrap : InWaveTrapSet (kappa c) (MChi p) U :=
    hbound.inWaveTrapSet hU
  have hU_nonneg : ∀ y, 0 ≤ U y := fun y => (hbound.pos y).le
  have hV_nonneg : 0 ≤ frozenElliptic p U x :=
    frozenElliptic_nonneg p hU_nonneg x
  have hV_le : frozenElliptic p U x ≤ (MChi p) ^ p.γ :=
    frozenElliptic_le_rpow_of_inWaveTrapSet p hM_pos htrap x
  have hV_abs : |frozenElliptic p U x| ≤ (MChi p) ^ p.γ := by
    simpa [abs_of_nonneg hV_nonneg] using hV_le
  have hV_deriv_abs :
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
    frozenElliptic_deriv_abs_le p hU hU_nonneg x
  exact ⟨hV_abs, le_trans hV_deriv_abs hV_le⟩
/-- Chemotaxis derivative expansion via product rule + V'' substitution.
For a traveling wave (U,V), the chemotaxis term `deriv (U^m · V')` admits
a closed-form expansion using `ode_V` (which gives V'' = V - U^γ)
and the product rule, provided U and V' are differentiable at x. -/
theorem wave_chemotaxis_deriv_expand
    (p : CMParams) {U V : ℝ → ℝ} {x : ℝ}
    (hU_diff : DifferentiableAt ℝ U x)
    (hVderiv_diff : DifferentiableAt ℝ (deriv V) x)
    (hU_nonneg : 0 ≤ U x)
    (hode_V : iteratedDeriv 2 V x = V x - (U x) ^ p.γ) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      deriv U x * p.m * (U x) ^ (p.m - 1) * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) := by
  have _ := hU_nonneg
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    hU_diff.hasDerivAt.rpow_const (Or.inr p.hm)
  have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hV_deriv : HasDerivAt (deriv V) (V x - (U x) ^ p.γ) x := by
    have h : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      rw [← hiD2]; exact hode_V
    exact hVderiv_diff.hasDerivAt.congr_deriv h
  have hprod := hU_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (U y) ^ p.m * deriv V y) =
      (fun y => (U y) ^ p.m) * deriv V := by
    ext y; simp [Pi.mul_apply]
  rw [hfun_eq, hprod.deriv]
/-- MChi ≥ 1 for any traveling wave with tail bound (since U → 1 at -∞). -/
theorem MChi_ge_one_of_travelingWave
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hbound : HasWaveUpperTailBound p c U) :
    1 ≤ MChi p := by
  by_contra hcontra
  push Not at hcontra
  have hU_to_one : Tendsto U atBot (𝓝 1) := hTW.lim_neg_inf.1
  have hev : ∀ᶠ N in atBot, MChi p < U N :=
    hU_to_one (Ioi_mem_nhds hcontra)
  obtain ⟨N, hN⟩ := hev.exists
  exact absurd (hbound.le_MChi N) (not_le.mpr hN)
/-- W = V - FE is C² globally if V and FE both are. -/
theorem W_C2_globally_of_V_C2_globally
    {V FE : ℝ → ℝ}
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hFE_diff : Differentiable ℝ FE)
    (hFE_deriv_diff : Differentiable ℝ (deriv FE)) :
    Differentiable ℝ (fun y => V y - FE y) ∧
    Differentiable ℝ (deriv (fun y => V y - FE y)) := by
  refine ⟨hV_diff.sub hFE_diff, ?_⟩
  have h_deriv_eq : deriv (fun y => V y - FE y) = fun y => deriv V y - deriv FE y := by
    funext y
    exact deriv_sub (hV_diff y) (hFE_diff y)
  rw [h_deriv_eq]
  exact hV_deriv_diff.sub hFE_deriv_diff
/-- frozenElliptic is bounded (signal bound from Lemma 5.1). -/
theorem frozenElliptic_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |frozenElliptic p U x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).1
/-- deriv frozenElliptic is bounded. -/
theorem frozenElliptic_deriv_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |deriv (frozenElliptic p U) x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).2
/-- KEY APPLICATION: Under V's C² regularity (Differentiable + deriv V Differentiable)
+ V bounded + deriv V bounded + V satisfies the iteratedDeriv ODE + frozenElliptic
satisfies its ODE: V = frozenElliptic p U.

This uses bounded_solution_unique_of_iteratedDeriv_two_eq.
Currently this requires V C² as input — the regularity bootstrap from continuous to
C² is the missing piece (requires Picard-Lindelöf application). -/
theorem V_eq_frozenElliptic_strong
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hode_V : ∀ x, iteratedDeriv 2 V x - V x + (U x) ^ p.γ = 0)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U := by
  have hU_bdd : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  -- W = V - frozenElliptic
  set W : ℝ → ℝ := fun x => V x - frozenElliptic p U x with hW_def
  -- W is C² globally
  have hW_C2 : Differentiable ℝ W ∧ Differentiable ℝ (deriv W) :=
    W_C2_globally_of_V_C2_globally hV_diff hV_deriv_diff
      (frozenElliptic_differentiable p hU_bdd hU_nn)
      (fun x => frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
  -- W satisfies W'' = W
  have hW_ode : ∀ x, deriv (deriv W) x = W x := by
    intro x
    have hV_eq : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      have h := hode_V x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    have hFE_eq : deriv (deriv (frozenElliptic p U)) x =
        frozenElliptic p U x - (U x) ^ p.γ :=
      frozenElliptic_deriv_deriv_eq p hU_bdd hU_nn x
    have h_deriv_W_eq : deriv W = fun y => deriv V y - deriv (frozenElliptic p U) y := by
      funext y
      exact deriv_sub (hV_diff y) (frozenElliptic_differentiable p hU_bdd hU_nn y)
    have h_dd_W : deriv (deriv W) x = deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x := by
      rw [h_deriv_W_eq]
      exact deriv_sub (hV_deriv_diff x) (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
    rw [h_dd_W, hV_eq, hFE_eq]
    change V x - (U x) ^ p.γ - (frozenElliptic p U x - (U x) ^ p.γ) = W x
    rw [hW_def]; ring
  -- W bounded
  have hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M := by
    obtain ⟨MV, hMV⟩ := hV_bdd
    have hFE := frozenElliptic_bounded p hU_bdd hbound
    obtain ⟨MFE, hMFE⟩ := hFE
    refine ⟨MV + MFE, fun x => ?_⟩
    have h1 : |W x| ≤ |V x| + |frozenElliptic p U x| := by
      rw [hW_def]; exact abs_sub _ _
    linarith [hMV x, hMFE x]
  -- deriv W bounded
  have hW_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M := by
    obtain ⟨MV', hMV'⟩ := hV_deriv_bdd
    have hFE := frozenElliptic_deriv_bounded p hU_bdd hbound
    obtain ⟨MFE', hMFE'⟩ := hFE
    refine ⟨MV' + MFE', fun x => ?_⟩
    have h_deriv_W_eq : deriv W x = deriv V x - deriv (frozenElliptic p U) x :=
      deriv_sub (hV_diff x) (frozenElliptic_differentiable p hU_bdd hU_nn x)
    rw [h_deriv_W_eq]
    have h1 : |deriv V x - deriv (frozenElliptic p U) x| ≤
        |deriv V x| + |deriv (frozenElliptic p U) x| := abs_sub _ _
    linarith [hMV' x, hMFE' x]
  -- iteratedDeriv 2 W x = W x (using deriv (deriv W) form)
  have hW_iD2 : ∀ x, deriv (deriv W) x = W x := hW_ode
  -- Apply bounded_solution_unique
  have h_W_zero : ∀ x, W x = 0 :=
    bounded_solution_unique_of_iteratedDeriv_two_eq hW_C2.1 hW_C2.2 hW_iD2
      hW_bdd hW_deriv_bdd
  funext x
  have := h_W_zero x
  change V x = frozenElliptic p U x
  rw [hW_def] at this
  linarith
/-- TravelingWaveRegularity directly gives V bounded. -/
theorem V_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).1⟩
/-- TravelingWaveRegularity directly gives deriv V bounded. -/
theorem V_deriv_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |deriv V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).2⟩
/-- Cleanest bridge IsTravelingWave + Regularity → V = frozenElliptic. -/
theorem IsTravelingWave.V_eq_frozenElliptic_full
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    V = frozenElliptic p U :=
  V_eq_frozenElliptic_strong hbound hreg.U_cont hTW.ode_V
    (fun x => hreg.V_diff x) (fun x => hreg.V_deriv_diff x)
    (V_bdd_of_TravelingWaveRegularity hreg)
    (V_deriv_bdd_of_TravelingWaveRegularity hreg)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The formal weighted first population derivative is the actual spatial
derivative. -/
theorem weightedPopulation_space_hasDerivAt
    {η t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu : DifferentiableAt ℝ (u t) x) (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (weightedPopulation η u U t)
      (weightedPopulationX η u U t x) x := by
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsub := hu.hasDerivAt.sub hU.hasDerivAt
  have hprod := hexp.mul hsub
  change HasDerivAt (fun y => Real.exp (η * y) * (u t y - U y))
    (η * (Real.exp (η * x) * (u t x - U x)) +
      Real.exp (η * x) * (deriv (u t) x - deriv U x)) x
  refine hprod.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise convergence together with a uniform square-integral bound
puts the limit in `L2`.  This is the endpoint-safe Fatou step used after the
generator cancellation; no dominating function is assumed. -/
theorem integrable_sq_of_pointwise_tendsto_of_uniform_integral_le
    {G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hG_meas : ∀ n, AEStronglyMeasurable (G n) volume)
    (hG_sq : ∀ n, Integrable (fun x : ℝ => (G n x) ^ 2) volume)
    (hbound : ∀ n, (∫ x : ℝ, (G n x) ^ 2) ≤ C)
    (hconv : ∀ x, Tendsto (fun n => G n x) atTop (nhds (f x))) :
    Integrable (fun x : ℝ => (f x) ^ 2) volume ∧
      (∫ x : ℝ, (f x) ^ 2) ≤ C := by
  let H : ℕ → ℝ → ℝ := fun n x => (G n x) ^ 2
  let F : ℝ → ℝ := fun x => (f x) ^ 2
  have hHF : ∀ᵐ x ∂volume, Tendsto (fun n => H n x) atTop (nhds (F x)) := by
    filter_upwards with x
    exact (continuous_pow 2).continuousAt.tendsto.comp (hconv x)
  have hHmeas : ∀ n, AEStronglyMeasurable (H n) volume := by
    intro n
    exact (hG_meas n).pow 2
  have hlintegral_le : ∀ n,
      (∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) ≤ ENNReal.ofReal C := by
    intro n
    have hnonneg : ∀ x : ℝ, 0 ≤ H n x := fun x => sq_nonneg _
    calc
      (∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) =
          ∫⁻ x : ℝ, ENNReal.ofReal (H n x) ∂volume := by
        apply lintegral_congr
        intro x
        exact Real.enorm_of_nonneg (hnonneg x)
      _ = ENNReal.ofReal (∫ x : ℝ, H n x) :=
        (ofReal_integral_eq_lintegral_ofReal (by
          simpa only [H] using hG_sq n)
          (Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [H] using hbound n
  have hliminf_le :
      liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop ≤
        ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall hlintegral_le)
  have hliminf_ne :
      liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop ≠ ⊤ :=
    (lt_of_le_of_lt hliminf_le ENNReal.ofReal_lt_top).ne
  have hFint : Integrable F volume :=
    MeasureTheory.integrable_of_tendsto hHF hHmeas hliminf_ne
  refine ⟨by simpa only [F] using hFint, ?_⟩
  have hfatou :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) ≤
        liminf (fun n => ∫⁻ x : ℝ, ‖H n x‖ₑ ∂volume) atTop :=
    lintegral_enorm_le_liminf_of_tendsto hHF
      (fun n => (hHmeas n).aemeasurable.enorm)
  have hlintegralF_le :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) ≤ ENNReal.ofReal C :=
    hfatou.trans hliminf_le
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := fun x => sq_nonneg _
  have hlintegralF_eq :
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) =
        ENNReal.ofReal (∫ x : ℝ, F x) := by
    calc
      (∫⁻ x : ℝ, ‖F x‖ₑ ∂volume) =
          ∫⁻ x : ℝ, ENNReal.ofReal (F x) ∂volume := by
        apply lintegral_congr
        intro x
        exact Real.enorm_of_nonneg (hF_nonneg x)
      _ = ENNReal.ofReal (∫ x : ℝ, F x) :=
        (ofReal_integral_eq_lintegral_ofReal hFint
          (Eventually.of_forall hF_nonneg)).symm
  have hC : 0 ≤ C := by
    have hzero : 0 ≤ ∫ x : ℝ, (G 0 x) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    exact hzero.trans (hbound 0)
  rw [hlintegralF_eq, ENNReal.ofReal_le_ofReal_iff hC] at hlintegralF_le
  simpa only [F] using hlintegralF_le
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set MeasureTheory Real
noncomputable section
namespace Chemotaxis.Paper1
/-- A uniform height bound and a faster exponential perturbation envelope
combine into the paper's scaled upper barrier.  The proof treats the two
halves of the line separately: the height bound controls the left half, while
the strict-or-equal exponent ordering controls the right half. -/
theorem le_scaledUpperBarrier_of_uniform_bound_and_weighted_envelope
    {q U : ℝ → ℝ} {kappa eta C S Q : ℝ}
    (hkappa : 0 < kappa) (hkappaEta : kappa ≤ eta)
    (hC : 0 ≤ C) (hQ : max S (1 + C) ≤ Q)
    (hqS : ∀ x, q x ≤ S)
    (hUexp : ∀ x, U x ≤ Real.exp (-kappa * x))
    (henv : ∀ x, |q x - U x| ≤ C * Real.exp (-eta * x)) :
    ∀ x, q x ≤ scaledUpperBarrier kappa Q x := by
  have hQoneC : 1 + C ≤ Q := (le_max_right S (1 + C)).trans hQ
  have hSQ : S ≤ Q := (le_max_left S (1 + C)).trans hQ
  have hQ0 : 0 ≤ Q := by linarith
  intro x
  apply le_min
  · exact (hqS x).trans hSQ
  · by_cases hx : 0 ≤ x
    · have hexp : Real.exp (-eta * x) ≤ Real.exp (-kappa * x) := by
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hCexp : C * Real.exp (-eta * x) ≤
          C * Real.exp (-kappa * x) :=
        mul_le_mul_of_nonneg_left hexp hC
      calc
        q x ≤ U x + |q x - U x| := by
          linarith [le_abs_self (q x - U x)]
        _ ≤ Real.exp (-kappa * x) + C * Real.exp (-eta * x) :=
          add_le_add (hUexp x) (henv x)
        _ ≤ Real.exp (-kappa * x) + C * Real.exp (-kappa * x) :=
          add_le_add_right hCexp _
        _ = (1 + C) * Real.exp (-kappa * x) := by ring
        _ ≤ Q * Real.exp (-kappa * x) :=
          mul_le_mul_of_nonneg_right hQoneC (Real.exp_nonneg _)
    · have hx' : x ≤ 0 := le_of_not_ge hx
      have hexpOne : 1 ≤ Real.exp (-kappa * x) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact (hqS x).trans (hSQ.trans
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hexpOne hQ0))
/-- Time-family wrapper for the scaled trap.  All constants are common on the
closed slab, which is the non-circular interface needed by the later barrier
comparison. -/
theorem inTimeWaveTrapSet_of_uniform_bound_and_weighted_envelope
    {q : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {kappa eta C S Q T : ℝ}
    (hkappa : 0 < kappa) (hkappaEta : kappa ≤ eta)
    (hC : 0 ≤ C) (hQ : max S (1 + C) ≤ Q)
    (hqC : ∀ t ∈ Set.Icc (0 : ℝ) T, IsCUnifBdd (q t))
    (hq0 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, 0 ≤ q t x)
    (hqS : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, q t x ≤ S)
    (hUexp : ∀ x, U x ≤ Real.exp (-kappa * x))
    (henv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      |q t x - U x| ≤ C * Real.exp (-eta * x)) :
    InTimeWaveTrapSet kappa Q T q := by
  intro t ht
  refine ⟨hqC t ht, ?_⟩
  intro x
  exact ⟨hq0 t ht x,
    le_scaledUpperBarrier_of_uniform_bound_and_weighted_envelope
      hkappa hkappaEta hC hQ (hqS t ht) hUexp (henv t ht) x⟩
end Chemotaxis.Paper1
end
end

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
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem WholeLineCauchyCeilingRegime.of_nonpositive
    {p : CMParams} (hχ : p.χ ≤ 0) :
    WholeLineCauchyCeilingRegime p :=
  Or.inl hχ
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Two square-integrable continuous real fields have an integrable product.
This is the whole-line Young inequality in the exact form needed for the
energy boundary terms. -/
theorem integrable_mul_of_sq_integrable_of_continuous
    {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x => (f x) ^ 2))
    (hg2 : Integrable (fun x => (g x) ^ 2)) :
    Integrable (fun x => f x * g x) := by
  let dom : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * (f x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2
  have hdom : Integrable dom := by
    dsimp [dom]
    exact (hf2.const_mul (1 / 2 : ℝ)).add
      (hg2.const_mul (1 / 2 : ℝ))
  refine Integrable.mono' hdom (hf.mul hg).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  have hyoung := two_mul_le_add_sq |f x| |g x|
  rw [sq_abs, sq_abs] at hyoung
  dsimp [dom]
  rw [abs_mul]
  nlinarith
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- A continuously differentiable real function whose value and derivative
are square-integrable is uniformly bounded.  The displayed constant is the
unit-interval Agmon bound with both local integrals enlarged to the whole
line. -/
theorem wholeLine_H1_sq_pointwise_le
    {f f' : ℝ → ℝ}
    (hf : Continuous f)
    (hf' : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf2 : Integrable (fun x => f x ^ 2))
    (hf'2 : Integrable (fun x => f' x ^ 2))
    (x : ℝ) :
    f x ^ 2 ≤
      2 * (∫ y, f y ^ 2) +
        2 * Real.sqrt (∫ y, f y ^ 2) *
          Real.sqrt (∫ y, f' y ^ 2) := by
  let g : ℝ → ℝ := fun y => f (x + y)
  let g' : ℝ → ℝ := fun y => f' (x + y)
  have hg : Continuous g := hf.comp (continuous_const.add continuous_id)
  have hg' : Continuous g' := hf'.comp (continuous_const.add continuous_id)
  have hgderiv : ∀ y, HasDerivAt g (g' y) y := by
    intro y
    have hsimpa := (hderiv (x + y)).comp y
        ((hasDerivAt_const y x).add (hasDerivAt_id y))
    simp only [zero_add, mul_one, g, g'] at hsimpa ⊢; exact hsimpa
  have hg2 : Integrable (fun y => g y ^ 2) := by
    simpa [g, add_comm] using hf2.comp_add_right x
  have hg'2 : Integrable (fun y => g' y ^ 2) := by
    simpa [g', add_comm] using hf'2.comp_add_right x
  have hgg' : Integrable (fun y => g y * g' y) :=
    integrable_mul_of_sq_integrable_of_continuous hg hg' hg2 hg'2
  have hlocal := Chemotaxis.GagliardoNirenberg.agmon_inequality_interval
    (L := (1 : ℝ)) (by norm_num) hg.continuousOn
    (fun y _hy => hgderiv y) (hg'.intervalIntegrable 0 1)
    hg2.intervalIntegrable hg'2.intervalIntegrable
    hgg'.intervalIntegrable (x := (0 : ℝ)) (by norm_num)
  have hI :
      (∫ y in (0 : ℝ)..1, g y ^ 2) ≤ ∫ y, g y ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun y => sq_nonneg (g y)) hg2
  have hI' :
      (∫ y in (0 : ℝ)..1, g' y ^ 2) ≤ ∫ y, g' y ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun y => sq_nonneg (g' y)) hg'2
  have hI0 : 0 ≤ ∫ y in (0 : ℝ)..1, g y ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => sq_nonneg (g y))
  have hI'0 : 0 ≤ ∫ y in (0 : ℝ)..1, g' y ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => sq_nonneg (g' y))
  have hsqrt := Real.sqrt_le_sqrt hI'
  have hprod :
      2 * Real.sqrt (∫ y in (0 : ℝ)..1, g y ^ 2) *
          Real.sqrt (∫ y in (0 : ℝ)..1, g' y ^ 2) ≤
        2 * Real.sqrt (∫ y, g y ^ 2) * Real.sqrt (∫ y, g' y ^ 2) := by
    have hsqrt0 : 0 ≤ Real.sqrt (∫ y in (0 : ℝ)..1, g y ^ 2) :=
      Real.sqrt_nonneg _
    have hsqrtI := Real.sqrt_le_sqrt hI
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hsqrtI (by norm_num)) hsqrt
      (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hbound := hlocal.trans (add_le_add (mul_le_mul_of_nonneg_left hI (by norm_num)) hprod)
  have hgint : (∫ y, g y ^ 2) = ∫ y, f y ^ 2 := by
    simpa [g] using
      (integral_add_left_eq_self (fun y : ℝ => f y ^ 2) x)
  have hg'int : (∫ y, g' y ^ 2) = ∫ y, f' y ^ 2 := by
    simpa [g'] using
      (integral_add_left_eq_self (fun y : ℝ => f' y ^ 2) x)
  simpa [g, hgint, hg'int] using hbound
/-- The formal weighted derivative is continuous under spatial `C²`
regularity of the solution slice and wave profile. -/
theorem weightedPopulationX_continuous
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U) :
    Continuous (weightedPopulationX eta u U t) := by
  have hW : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    fun_prop
  unfold weightedPopulationX
  exact (continuous_const.mul hW).add
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hu2.continuous_deriv (by norm_num)).sub
        (hU2.continuous_deriv (by norm_num))))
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
theorem capWeight_mono_R {eta : ℝ} (heta : 0 ≤ eta) (z : ℝ) :
    Monotone (fun R => capWeight eta R z) := by
  intro R₁ R₂ hR
  unfold capWeight
  have hexp : Real.exp (2 * eta * (z - R₂)) ≤
      Real.exp (2 * eta * (z - R₁)) := by
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
theorem capWeight_tendsto_full {eta : ℝ} (heta : 0 < eta) (z : ℝ) :
    Tendsto (fun R => capWeight eta R z) atTop
      (nhds (Real.exp (2 * eta * z))) := by
  have hlinear : Tendsto (fun R : ℝ => 2 * eta * (z - R)) atTop atBot := by
    have hneg : -2 * eta < 0 := by linarith
    have hbase : Tendsto (fun R : ℝ => (-2 * eta) * R + 2 * eta * z)
        atTop atBot :=
      tendsto_atBot_add_const_right _ (2 * eta * z)
        (tendsto_id.const_mul_atTop_of_neg hneg)
    convert hbase using 1
    funext R
    ring
  have hexp : Tendsto (fun R : ℝ => Real.exp (2 * eta * (z - R)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlinear
  have hden : Tendsto
      (fun R : ℝ => 1 + Real.exp (2 * eta * (z - R)))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hnum : Tendsto (fun _ : ℝ => Real.exp (2 * eta * z)) atTop
      (nhds (Real.exp (2 * eta * z))) := tendsto_const_nhds
  unfold capWeight
  have hsimpa := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0); simp only [div_one] at hsimpa ⊢;
  exact hsimpa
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
/-- A uniform bound for the elementary cap energies implies integrability of
the full exponential energy. -/
theorem fullWeightedL2_integrable_of_uniform_cap
    {eta C : ℝ} (heta : 0 < eta) {w : ℝ → ℝ} (hw : Continuous w)
    (hcap : ∀ n : ℕ,
      Integrable (fun z => capWeight eta (n : ℝ) z * |w z| ^ 2))
    (hbound : ∀ n : ℕ,
      (∫ z : ℝ, capWeight eta (n : ℝ) z * |w z| ^ 2) ≤ C) :
    Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2) := by
  let G : ℕ → ℝ → ℝ :=
    fun n z => capWeight eta (n : ℝ) z * |w z| ^ 2
  let F : ℝ → ℝ := fun z => Real.exp (2 * eta * z) * |w z| ^ 2
  have hGF : ∀ᵐ z : ℝ ∂volume,
      Tendsto (fun n => G n z) atTop (nhds (F z)) := by
    filter_upwards with z
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hweight := (capWeight_tendsto_full heta z).comp hnat
    simpa only [G, F, Function.comp_apply, sq_abs] using
      hweight.mul_const (w z ^ 2)
  have hGmeas : ∀ n : ℕ, AEStronglyMeasurable (G n) volume := by
    intro n
    exact ((capWeight_continuous eta (n : ℝ)).mul
      (hw.abs.pow 2)).aestronglyMeasurable
  have hlintegral_le : ∀ n : ℕ,
      (∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) ≤ ENNReal.ofReal C := by
    intro n
    have hnonneg : ∀ z : ℝ, 0 ≤ G n z := fun z =>
      mul_nonneg (capWeight_pos eta (n : ℝ) z).le (sq_nonneg _)
    calc
      (∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) =
          ∫⁻ z : ℝ, ENNReal.ofReal (G n z) ∂volume := by
        apply lintegral_congr
        intro z
        exact Real.enorm_of_nonneg (hnonneg z)
      _ = ENNReal.ofReal (∫ z : ℝ, G n z) :=
        (ofReal_integral_eq_lintegral_ofReal (hcap n)
          (Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        simpa [G] using hbound n
  have hliminf_le :
      liminf (fun n => ∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) atTop ≤
        ENNReal.ofReal C :=
    liminf_le_of_frequently_le' (Frequently.of_forall hlintegral_le)
  have hliminf_ne :
      liminf (fun n => ∫⁻ z : ℝ, ‖G n z‖ₑ ∂volume) atTop ≠ ⊤ :=
    (lt_of_le_of_lt hliminf_le ENNReal.ofReal_lt_top).ne
  exact MeasureTheory.integrable_of_tendsto hGF hGmeas hliminf_ne
/-- The cap energies converge to the full exponential energy once the latter
is known finite. -/
theorem tentEnergy_mono_limit
    {eta : ℝ} (heta : 0 < eta) {w : ℝ → ℝ} (hw : Continuous w)
    (hfull : Integrable (fun z => Real.exp (2 * eta * z) * |w z| ^ 2)) :
    Tendsto
      (fun n : ℕ => ∫ z : ℝ, capWeight eta (n : ℝ) z * |w z| ^ 2)
      atTop
      (nhds (∫ z : ℝ, Real.exp (2 * eta * z) * |w z| ^ 2)) := by
  apply integral_tendsto_of_tendsto_of_monotone
  · intro n
    exact capWeight_mul_sq_integrable_of_full hw hfull
  · exact hfull
  · filter_upwards with z
    intro n m hnm
    exact mul_le_mul_of_nonneg_right
      (capWeight_mono_R heta.le z (Nat.cast_le.mpr hnm)) (sq_nonneg _)
  · filter_upwards with z
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, sq_abs] using
      ((capWeight_tendsto_full heta z).comp hnat).mul_const
      (w z ^ 2)
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The formal weighted first derivative has exactly one exponential factor
in front of the raw derivative bracket. -/
theorem weightedPopulationX_eq_exp_mul_rawPopulationX
    (eta : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    weightedPopulationX eta u U t x =
      Real.exp (eta * x) * rawPopulationX eta u U t x := by
  simp [weightedPopulationX, weightedPopulation,
    rawPopulationX]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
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
/-- Strong continuity at the restart endpoint survives the moving spatial
translation. -/
theorem wholeLineCauchyMovingHeatBUCTotalVal_continuousAt_zero
    (c : ℝ) (f : WholeLineBUC) (x : ℝ) :
    ContinuousAt (fun t : ℝ =>
      wholeLineCauchyMovingHeatBUCTotalVal c t f x) 0 := by
  have hpair : ContinuousAt (fun t : ℝ =>
      (wholeLineCauchyHeatBUCTotal t f, x + c * t)) 0 :=
    (wholeLineCauchyHeatBUCTotal_continuousAt_zero f).prodMk
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
  have heval : Continuous (fun z : WholeLineBUC × ℝ => z.1.1 z.2) := by
    fun_prop
  exact heval.continuousAt.comp hpair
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
/-- Two integrations by parts move the modified heat Hessian from the
Gaussian kernel onto a bounded `C2` input. -/
theorem wholeLineCauchyHeatHessOp_eq_heatOp_secondDeriv
    {f : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f))) :
    wholeLineCauchyHeatHessOp t f x =
      wholeLineCauchyHeatOp t (deriv (deriv f)) x := by
  calc
    wholeLineCauchyHeatHessOp t f x =
        wholeLineCauchyHeatGradOp t (deriv f) x :=
      wholeLineCauchyHeatHessOp_eq_gradOp_deriv
        ht hf hfd hfderiv hfdcont
    _ = wholeLineCauchyHeatOp t (deriv (deriv f)) x :=
      wholeLineCauchyHeatGradOp_eq_heatOp_deriv
        ht hfd hfdd hfdderiv hfddcont
/-- Moving-frame generator with all spatial derivatives transferred to the
input. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C2
    {c : ℝ} {f : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f))) :
    HasDerivAt (fun s : ℝ => wholeLineCauchyMovingHeatOp c s f x)
      (wholeLineCauchyHeatOp t (deriv (deriv f)) (x + c * t) +
        c * wholeLineCauchyHeatOp t (deriv f) (x + c * t) -
        wholeLineCauchyHeatOp t f (x + c * t)) t := by
  refine (wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C1
    ht hC hD hf hfd hfderiv hfdcont).congr_deriv ?_
  rw [wholeLineCauchyHeatHessOp_eq_heatOp_secondDeriv
    ht hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont]
/-- Measurability in the positive lag variable for the moving heat flow. -/
theorem wholeLineCauchyMovingHeatOp_aestronglyMeasurable
    {c x : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable
      (fun t : ℝ => wholeLineCauchyMovingHeatOp c t f x) volume := by
  let J : ℝ × ℝ → ℝ := fun q =>
    Real.exp (-q.1) * heatKernel q.1 (x + c * q.1 - q.2) * f q.2
  have hJ : AEStronglyMeasurable J (volume.prod volume) := by
    have hker : AEStronglyMeasurable
        (fun q : ℝ × ℝ => heatKernel q.1 (x + c * q.1 - q.2))
        (volume.prod volume) := by
      unfold heatKernel
      fun_prop
    exact ((Real.continuous_exp.comp
      (continuous_fst.neg)).aestronglyMeasurable.mul hker) |>.mul
        (hf.comp continuous_snd).aestronglyMeasurable
  have hint : AEStronglyMeasurable
      (fun t : ℝ => ∫ y : ℝ, J (t, y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume) (f := J) hJ
  have heq : (fun t : ℝ => wholeLineCauchyMovingHeatOp c t f x) =
      fun t => ∫ y : ℝ, J (t, y) := by
    funext t
    unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp
      modifiedSemigroup heatSemigroup
    dsimp [J]
    rw [show (fun y : ℝ => Real.exp (-t) *
        heatKernel t (x + c * t - y) * f y) =
      fun y => Real.exp (-t) *
        (heatKernel t (x + c * t - y) * f y) by
          funext y
          ring]
    rw [MeasureTheory.integral_const_mul]
  rw [heq]
  exact hint
/-- A bounded continuous source has an interval-integrable moving heat
history on every finite positive lag interval. -/
theorem wholeLineCauchyMovingHeatOp_intervalIntegrable
    {c t x M : ℝ} {f : ℝ → ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hf : Continuous f) (hfb : ∀ y, |f y| ≤ M) :
    IntervalIntegrable
      (fun r : ℝ => wholeLineCauchyMovingHeatOp c r f x) volume 0 t := by
  apply intervalIntegrable_of_aestronglyMeasurable_of_norm_le ht.le
    (wholeLineCauchyMovingHeatOp_aestronglyMeasurable hf)
  · intro r hr
    rw [Real.norm_eq_abs]
    exact wholeLineCauchyHeatOp_abs_bound_of_nonneg_time hfb hM
      hf.aestronglyMeasurable hr.1 (x + c * r)
/-- If a bounded `C2` profile solves the stationary equation for the moving
generator, differentiation of its moving heat orbit gives minus the moved
source. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
    {c : ℝ} {f source : ℝ → ℝ} {t x C D E : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f)))
    (hbalance : ∀ y,
      deriv (deriv f) y + c * deriv f y - f y = -source y) :
    HasDerivAt (fun r : ℝ => wholeLineCauchyMovingHeatOp c r f x)
      (-wholeLineCauchyMovingHeatOp c t source x) t := by
  have hgen := wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C2
    (c := c) (x := x)
    ht hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont
  apply hgen.congr_deriv
  let z := x + c * t
  have hfdd_meas : AEStronglyMeasurable (deriv (deriv f)) volume :=
    hfddcont.aestronglyMeasurable
  have hfd_meas : AEStronglyMeasurable (deriv f) volume :=
    hfdcont.aestronglyMeasurable
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 (fun y => (hfderiv y).continuousAt)
  have hf_meas : AEStronglyMeasurable f volume := hf_cont.aestronglyMeasurable
  have hcfd : ∀ y, |c * deriv f y| ≤ |c| * D := by
    intro y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfd y) (abs_nonneg c)
  have hcfd_meas : AEStronglyMeasurable (fun y => c * deriv f y) volume :=
    hfd_meas.const_mul c
  have hsum : ∀ y,
      |deriv (deriv f) y + c * deriv f y| ≤ E + |c| * D := by
    intro y
    exact (abs_add_le _ _).trans (add_le_add (hfdd y) (hcfd y))
  have hsum_meas : AEStronglyMeasurable
      (fun y => deriv (deriv f) y + c * deriv f y) volume :=
    hfdd_meas.add hcfd_meas
  have hadd := modifiedSemigroup_add_bounded hfdd hcfd
    hfdd_meas hcfd_meas ht z
  have hsub := modifiedSemigroup_sub_bounded hsum hf
    hsum_meas hf_meas ht z
  have hcmul := modifiedSemigroup_const_mul c (deriv f) t z
  have hpoint : (fun y =>
      deriv (deriv f) y + c * deriv f y - f y) = fun y => -source y := by
    funext y
    exact hbalance y
  unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp
  rw [← hcmul, ← hadd, ← hsub, hpoint, modifiedSemigroup_neg]
/-- Actual stationary mild identity for the moving generator `dxx+c*dx-I`.
The time integral is written in lag variables, so the only endpoint issue is
the BUC strong continuity of the homogeneous orbit at lag zero. -/
theorem wholeLine_stationary_mild_identity_of_bounded_C2
    {c : ℝ} {f source : ℝ → ℝ} {t x C D E M : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ C)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfdd : ∀ y, |deriv (deriv f) y| ≤ E)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdderiv : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hfdcont : Continuous (deriv f))
    (hfddcont : Continuous (deriv (deriv f)))
    (hfunif : UniformContinuous f)
    (hsource_cont : Continuous source)
    (hsource_bound : ∀ y, |source y| ≤ M)
    (hbalance : ∀ y,
      deriv (deriv f) y + c * deriv f y - f y = -source y) :
    f x = wholeLineCauchyMovingHeatOp c t f x +
      ∫ r in (0 : ℝ)..t, wholeLineCauchyMovingHeatOp c r source x := by
  let fBUC : WholeLineBUC := wholeLineBUCOfUniformBound f hfunif C hf
  let path : ℝ → ℝ := fun r => wholeLineCauchyMovingHeatOp c r f x
  let sourcePath : ℝ → ℝ := fun r =>
    wholeLineCauchyMovingHeatOp c r source x
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt path (-sourcePath r) r := by
    intro r hr
    exact wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
      hr.1 hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont hbalance
  have hint : IntervalIntegrable (fun r => -sourcePath r) volume 0 t :=
    (wholeLineCauchyMovingHeatOp_intervalIntegrable ht hM
      hsource_cont hsource_bound).neg
  have hzero : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    have htotal : Tendsto
        (fun r : ℝ => wholeLineCauchyMovingHeatBUCTotalVal c r fBUC x)
        (𝓝[>] (0 : ℝ))
        (𝓝 (wholeLineCauchyMovingHeatBUCTotalVal c 0 fBUC x)) :=
      (wholeLineCauchyMovingHeatBUCTotalVal_continuousAt_zero c fBUC x).continuousWithinAt
    have heq : path =ᶠ[𝓝[>] (0 : ℝ)] fun r =>
        wholeLineCauchyMovingHeatBUCTotalVal c r fBUC x := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (wholeLineCauchyMovingHeatBUCTotalVal_of_pos hr fBUC x).symm
    simpa [path, fBUC] using htotal.congr' heq.symm
  have htend : Tendsto path (𝓝[<] t)
      (𝓝 (wholeLineCauchyMovingHeatOp c t f x)) := by
    have hcont : ContinuousAt path t := by
      simpa [path] using
        (wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_stationary_balance
          (x := x) ht hC hD hf hfd hfdd hfderiv hfdderiv hfdcont hfddcont
          hbalance).continuousAt
    exact hcont.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    ht hderiv hint hzero htend
  rw [intervalIntegral.integral_neg] at hftc
  dsimp [path, sourcePath] at hftc
  linarith
/-- Exact stationary balance for the moving generator. -/
theorem wholeLineTravelingWave_movingGenerator_balance
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) :
    deriv (deriv U) x + c * deriv U x - U x +
      wholeLineTravelingWaveShiftedSource p U V x = 0 := by
  have hode := hTW.ode_U x
  have hiter : iteratedDeriv 2 U = deriv (deriv U) := by
    rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ]
    rw [show 1 = 0 + 1 by norm_num, iteratedDeriv_succ]
    rfl
  rw [hiter] at hode
  change deriv (deriv U) x + c * deriv U x -
      p.χ * deriv (fun y => (U y) ^ p.m * deriv V y) x +
      U x * (1 - (U x) ^ p.α) = 0 at hode
  unfold wholeLineTravelingWaveShiftedSource wholeLineTravelingWaveFlux
    wholeLineCauchyShiftedReaction wholeLineLogisticSource reactionFun
  linear_combination hode
/-- Traveling-wave specialization of the actual stationary mild identity.
The remaining hypotheses are precisely global bounds and continuity of the
second derivative/source needed to justify the whole-line Gaussian FTC; the
stationary equation itself is discharged by `Chemotaxis.Paper1.IsTravelingWave.ode_U`. -/
theorem IsTravelingWave.stationary_mild_identity
    (p : CMParams) {c t x D E M : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (ht : 0 < t) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hsource_cont : Continuous
      (wholeLineTravelingWaveShiftedSource p U V))
    (hsource_bound : ∀ y,
      |wholeLineTravelingWaveShiftedSource p U V y| ≤ M) :
    U x = wholeLineCauchyMovingHeatOp c t U x +
      ∫ r in (0 : ℝ)..t,
        wholeLineCauchyMovingHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x := by
  have hC : 0 ≤ MChi p :=
    le_trans (hbound.pos 0).le (hbound.le_MChi 0)
  apply wholeLine_stationary_mild_identity_of_bounded_C2
    ht hC hD hM (fun y => by
      rw [abs_of_pos (hbound.pos y)]
      exact hbound.le_MChi y)
    hUd hUdd
    (fun y => (hreg.U_diff y).hasDerivAt)
    (fun y => (hreg.deriv_U_diff y).hasDerivAt)
    hreg.deriv_U_cont hUddcont
    (travelingWave_U_uniformContinuous hTW hreg.U_cont)
    hsource_cont hsource_bound
  intro y
  have hbal := wholeLineTravelingWave_movingGenerator_balance
    p hTW (x := y)
  linarith
/-- Moving heat applied to the stationary shifted source splits into the
kernel-gradient flux leg and the shifted reaction leg. -/
theorem wholeLineTravelingWaveShiftedSource_movingHeat_eq
    (p : CMParams) {c t x F D R : ℝ} {U V : ℝ → ℝ}
    (ht : 0 < t)
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ D)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U)) :
    movingFrameHeatOp c t
        (wholeLineTravelingWaveShiftedSource p U V) x =
      (-p.χ) * movingFrameHeatGradOp c t
        (wholeLineTravelingWaveFlux p U V) x +
      movingFrameHeatOp c t
        (wholeLineCauchyShiftedReaction p U) x := by
  let z := x + c * t
  have hscaled : ∀ y,
      |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| ≤ |p.χ| * D := by
    intro y
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ)
  have hscaled_meas : AEStronglyMeasurable
      (fun y => -p.χ * deriv (wholeLineTravelingWaveFlux p U V) y) volume :=
    hfluxd_cont.aestronglyMeasurable.const_mul (-p.χ)
  have hreact_meas : AEStronglyMeasurable
      (wholeLineCauchyShiftedReaction p U) volume :=
    hreact_cont.aestronglyMeasurable
  have hadd := modifiedSemigroup_add_bounded hscaled hreact
    hscaled_meas hreact_meas ht z
  have hcmul := modifiedSemigroup_const_mul (-p.χ)
    (deriv (wholeLineTravelingWaveFlux p U V)) t z
  have hgrad := wholeLineCauchyHeatGradOp_eq_heatOp_deriv
    (x := z) ht hflux hfluxd hflux_has hfluxd_cont
  unfold movingFrameHeatOp movingFrameHeatGradOp
    wholeLineTravelingWaveShiftedSource wholeLineCauchyHeatOp at *
  rw [hadd, hcmul, ← hgrad]
/-- Stationary traveling-wave mild formula in the same divergence/value
splitting used by the canonical Cauchy restart. -/
theorem IsTravelingWave.stationary_divergence_mild_identity
    (p : CMParams) {c t x D E F FD R : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (ht : 0 < t) (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 t) :
    U x = movingFrameHeatOp c t U x +
      (-p.χ) * (∫ r in (0 : ℝ)..t,
        movingFrameHeatGradOp c r
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineCauchyShiftedReaction p U) x := by
  have hsource_cont : Continuous
      (wholeLineTravelingWaveShiftedSource p U V) := by
    unfold wholeLineTravelingWaveShiftedSource
    exact (hfluxd_cont.const_mul (-p.χ)).add hreact_cont
  have hsource_bound : ∀ y,
      |wholeLineTravelingWaveShiftedSource p U V y| ≤ |p.χ| * FD + R := by
    intro y
    unfold wholeLineTravelingWaveShiftedSource
    calc
      |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y +
          wholeLineCauchyShiftedReaction p U y| ≤
        |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| +
          |wholeLineCauchyShiftedReaction p U y| := abs_add_le _ _
      _ ≤ |p.χ| * FD + R := by
        rw [abs_mul, abs_neg]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ))
          (hreact y)
  have hvalue := IsTravelingWave.stationary_mild_identity p hTW hbound hreg ht hD
    (add_nonneg (mul_nonneg (abs_nonneg p.χ) hFD) hR)
    hUd hUdd hUddcont hsource_cont hsource_bound (x := x)
  have hreact_int : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatOp c r
        (wholeLineCauchyShiftedReaction p U) x) volume 0 t := by
    exact wholeLineCauchyMovingHeatOp_intervalIntegrable
      ht hR hreact_cont hreact
  have hsplit :
      (∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x) =
      (-p.χ) * (∫ r in (0 : ℝ)..t,
        movingFrameHeatGradOp c r
          (wholeLineTravelingWaveFlux p U V) x) +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineCauchyShiftedReaction p U) x := by
    calc
      _ = ∫ r in (0 : ℝ)..t,
          ((-p.χ) * movingFrameHeatGradOp c r
              (wholeLineTravelingWaveFlux p U V) x +
            movingFrameHeatOp c r
              (wholeLineCauchyShiftedReaction p U) x) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with r hr
        rw [Set.uIoc_of_le ht.le] at hr
        exact wholeLineTravelingWaveShiftedSource_movingHeat_eq
          p hr.1 hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      _ = _ := by
        rw [intervalIntegral.integral_add (hgrad_int.const_mul (-p.χ))
          hreact_int, intervalIntegral.integral_const_mul]
  have hvalue' : U x = movingFrameHeatOp c t U x +
      ∫ r in (0 : ℝ)..t,
        movingFrameHeatOp c r
          (wholeLineTravelingWaveShiftedSource p U V) x := by
    simpa [wholeLineCauchyMovingHeatOp, movingFrameHeatOp] using hvalue
  rw [hsplit] at hvalue'
  simpa [add_assoc] using hvalue'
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
/-- The translated traveling-wave profile is a fixed point of the actual
clamped BUC mild map on every finite restart window.  The source bounds below
are exactly those consumed by the already proved stationary divergence mild
identity; in particular, this statement assumes no weighted spatial
derivative of the Cauchy solution. -/
theorem IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt
    (p : CMParams) {M T c a D E F FD R : ℝ}
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hT : 0 ≤ T) (hMChiM : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ t, 0 < t → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 t) :
    let hUM : ∀ x, |U x| ≤ M := fun x => by
      rw [abs_of_pos (hTW.U_pos x)]
      exact (hbound.le_MChi x).trans hMChiM
    let u₀ := wholeLineTranslatedProfileBUC
      U (travelingWave_U_uniformContinuous hTW hreg.U_cont) M hUM c a
    let W := wholeLineTranslatedProfileTrajectoryFrom hT
      U (travelingWave_U_uniformContinuous hTW hreg.U_cont) M hUM c a
    IsFixedPt (wholeLineCauchyBUCMildMap p
      (zero_le_one.trans
        ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChiM))
      hT u₀) W := by
  dsimp only
  have hM1 : 1 ≤ M :=
    (MChi_ge_one_of_travelingWave hTW hbound).trans hMChiM
  have hM : 0 ≤ M := zero_le_one.trans hM1
  have hUIcc : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := fun x =>
    ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChiM⟩
  apply wholeLineTranslatedProfileTrajectoryFrom_isFixedPt
    p hM hT U (travelingWave_U_uniformContinuous hTW hreg.U_cont)
      hUIcc c a
  intro t ht x
  have hVEq : V = frozenElliptic p U :=
    IsTravelingWave.V_eq_frozenElliptic_full hTW hbound hreg
  have hstat := IsTravelingWave.stationary_divergence_mild_identity
    p hTW hbound hreg ht hD hFD hR hUd hUdd hUddcont
      hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont
      (hgrad_int t ht x)
  have hsimpa := hstat; simp only [hVEq, neg_mul] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The physical truncated flux commutes with a spatial translation. -/
theorem wholeLineCauchyTruncatedFlux_comp_add_const
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (a x : ℝ) :
    wholeLineCauchyTruncatedFlux p M u (x + a) =
      wholeLineChemotaxisFlux p
        (fun y => wholeLineCauchyClampProfile M u (y + a)) x := by
  let q : ℝ → ℝ := wholeLineCauchyClampProfile M u
  have hq : IsCUnifBdd q :=
    wholeLineCauchyClampProfile_isCUnifBdd hM hu
  have hq0 : ∀ y, 0 ≤ q y := fun y =>
    (wholeLineCauchyClampProfile_mem_Icc hM u y).1
  unfold wholeLineCauchyTruncatedFlux wholeLineChemotaxisFlux
  change q (x + a) ^ p.m * deriv (frozenElliptic p q) (x + a) =
    q (x + a) ^ p.m *
      deriv (frozenElliptic p (fun y => q (y + a))) x
  rw [frozenElliptic_deriv_comp_add_const p hq hq0 a x]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- A cap-`L²` bound uniform over the concrete BUC Picard iterates passes to
the canonical fixed point by pointwise convergence and Fatou.  No claim that
BUC convergence itself implies weighted `L²` convergence is used. -/
theorem exists_capWeighted_mildFixedPoint_differenceL2_of_picard_uniform
    (p : CMParams) {M T eta R c B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta) (hB : 0 ≤ B)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (W : WholeLineBUCTrajectory T) (z : Set.Icc (0 : ℝ) T)
    (hpicard_sq : ∀ n, Integrable (fun x : ℝ =>
      (capWeightSqrt eta R x *
        ((((wholeLineCauchyBUCMildMap p hM hT u₀)^[n]) W z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1))) ^ 2) volume)
    (hpicard_bound : ∀ n, (∫ x : ℝ,
      (capWeightSqrt eta R x *
        ((((wholeLineCauchyBUCMildMap p hM hT u₀)^[n]) W z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1))) ^ 2) ≤ B ^ 2) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ∧
      ‖Z‖ ≤ B := by
  have _ := heta
  let Φ := wholeLineCauchyBUCMildMap p hM hT u₀
  let P := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let G : ℕ → ℝ → ℝ := fun n x =>
    capWeightSqrt eta R x *
      (((Φ^[n]) W z).1 (x + c * z.1) - (W z).1 (x + c * z.1))
  let f : ℝ → ℝ := fun x =>
    capWeightSqrt eta R x *
      ((P z).1 (x + c * z.1) - (W z).1 (x + c * z.1))
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    exact (((capWeightSqrt_continuous eta R).mul
      (((((Φ^[n]) W z).1.continuous.comp
          (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp
          (continuous_id.add continuous_const)))))).aestronglyMeasurable
  have hconv : ∀ x, Tendsto (fun n => G n x) atTop (nhds (f x)) := by
    intro x
    have htraj : Tendsto (fun n => (Φ^[n]) W) atTop (nhds P) := by
      simpa only [Φ, P, wholeLineCauchyBUCMildFixedPoint] using
        (wholeLineCauchyBUCMildMap_contracting
          p hM hT u₀ hsmall).tendsto_iterate_fixedPoint W
    have hslice : Tendsto (fun n => ((Φ^[n]) W) z) atTop (nhds (P z)) :=
      (ContinuousEvalConst.continuous_eval_const z).continuousAt.tendsto.comp
        htraj
    have hpoint : Tendsto
        (fun n => (((Φ^[n]) W z).1 (x + c * z.1))) atTop
        (nhds ((P z).1 (x + c * z.1))) :=
      (wholeLineBUCEvalCLM
        (x + c * z.1)).continuous.continuousAt.tendsto.comp
        hslice
    exact (tendsto_const_nhds.mul
      (hpoint.sub tendsto_const_nhds))
  have hfatou := integrable_sq_of_pointwise_tendsto_of_uniform_integral_le
    hG_meas (by simpa only [G] using hpicard_sq)
      (by simpa only [G] using hpicard_bound) hconv
  have hf_meas : AEStronglyMeasurable f volume := by
    exact (((capWeightSqrt_continuous eta R).mul
      ((((P z).1.continuous.comp
          (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp
          (continuous_id.add continuous_const)))))).aestronglyMeasurable
  let Z := wholeLineRealL2OfSqIntegrable f hf_meas hfatou.1
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hfatou.1, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq f hf_meas hfatou.1
  have hsq : ‖Z‖ ^ 2 ≤ B ^ 2 := hnormsq.le.trans hfatou.2
  dsimp only [f, P] at *
  nlinarith [norm_nonneg Z]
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
end Chemotaxis.Paper1
end
end

section
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A spatial difference quotient converges to the classical derivative as
the nonzero step tends to zero. -/
theorem spatialDifferenceQuotient_tendsto_deriv
    {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun h : ℝ => spatialDifferenceQuotient h f x)
      (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
  simpa only [spatialDifferenceQuotient, div_eq_mul_inv, smul_eq_mul,
    mul_comm] using hf.tendsto_slope_zero
/-- The conjugated raw quotient converges to `eta*f + f'` pointwise. -/
theorem rawSpatialDifferenceQuotient_tendsto
    {f : ℝ → ℝ} {x d eta : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun h : ℝ => rawSpatialDifferenceQuotient eta h f x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (eta * f x + d)) := by
  simpa only [rawSpatialDifferenceQuotient] using
    tendsto_const_nhds.add (spatialDifferenceQuotient_tendsto_deriv hf)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The positive-gap Gamma mass of the common cap kernel tends to zero as
the artificial time-damping rate tends to infinity. -/
theorem tendsto_capMildDampedKernelMass_atTop_zero
    (C : ℝ) :
    Tendsto
      (fun lambda : ℝ =>
        Chemotaxis.PDE.restartedKernelMassPositive C (1 / 2 : ℝ) lambda)
      atTop (nhds 0) := by
  have hinv : Tendsto (fun lambda : ℝ => 1 / lambda) atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero :
      Tendsto (fun lambda : ℝ => lambda⁻¹) atTop (nhds 0))
  have hrpow : Tendsto (fun lambda : ℝ => lambda ^ (-(1 / 2 : ℝ)))
      atTop (nhds 0) := by
    simpa only using tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))
  have hconst : Tendsto (fun _ : ℝ => C) atTop (nhds C) :=
    tendsto_const_nhds
  unfold Chemotaxis.PDE.restartedKernelMassPositive
  simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    zero_add, zero_mul, add_zero, mul_zero] using
    (hconst.mul
      (hinv.add (hrpow.mul_const (Real.Gamma (1 / 2 : ℝ)))))
/-- A positive artificial damping rate can always be chosen so that the
common cap-kernel mass is strictly below one. -/
theorem exists_pos_capMildDampedKernelMass_lt_one
    (C : ℝ) :
    ∃ lambda : ℝ, 0 < lambda ∧
      Chemotaxis.PDE.restartedKernelMassPositive
        C (1 / 2 : ℝ) lambda < 1 := by
  have hlim := tendsto_capMildDampedKernelMass_atTop_zero C
  have hlt : ∀ᶠ lambda in atTop,
      Chemotaxis.PDE.restartedKernelMassPositive
        C (1 / 2 : ℝ) lambda < 1 :=
    (tendsto_order.1 hlim).2 _ zero_lt_one
  have hboth : ∀ᶠ lambda in atTop,
      Chemotaxis.PDE.restartedKernelMassPositive
          C (1 / 2 : ℝ) lambda < 1 ∧ 0 < lambda :=
    hlt.and (eventually_gt_atTop (0 : ℝ))
  rcases hboth.exists with ⟨lambda, hlambda, hpos⟩
  exact ⟨lambda, hpos, hlambda⟩
/-- At a fixed cap, the damped Picard family passes to the canonical BUC
fixed point with the same explicit exponentially growing radius. -/
theorem exists_capWeighted_coMoving_mildFixedPoint_differenceL2_le_damped
    (p : CMParams) {M T eta R c B₀ lambda : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 ≤ eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hlambda : 0 < lambda)
    (hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_meas : Measurable (fun y : ℝ => u₀₂.1 y - u₀₁.1 y))
    (hdata_cap : Integrable (fun y : ℝ => capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, capWeight eta R y *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (z : Set.Icc (0 : ℝ) T) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ∧
      ‖Z‖ ≤ capMildDampedBallRadius p M T eta c B₀ lambda *
        Real.exp (lambda * z.1) := by
  rcases
      exists_bound_capWeighted_coMoving_bucMildPicardFrom_differenceL2_le_damped
        p hM hT heta heta_one hB₀ hlambda hq u₀₂ u₀₁ W hfixed
          hdata_meas hdata_cap hdata_energy with
    ⟨B, hBdef, _hB₀B, hB, hpicard⟩
  let Bz : ℝ := B * Real.exp (lambda * z.1)
  have hBz : 0 ≤ Bz := by
    dsimp only [Bz]
    exact mul_nonneg hB (Real.exp_nonneg _)
  have hpicard_energy : ∀ n : ℕ,
      Integrable (fun x : ℝ =>
        (capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ^ 2) ∧
      (∫ x : ℝ,
        (capWeightSqrt eta R x *
          ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
              (x + c * z.1) -
            (W z).1 (x + c * z.1))) ^ 2) ≤ Bz ^ 2 := by
    intro n
    obtain ⟨Zn, hZnrep, hZnnorm⟩ := hpicard n z
    have hraw := capEnergy_of_wholeLineRealL2_rep hBz Zn hZnrep hZnnorm
    constructor
    · refine hraw.1.congr (ae_of_all _ ?_)
      intro x
      exact (capWeightSqrt_mul_sq_eq eta R x
        ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
          (x + c * z.1) - (W z).1 (x + c * z.1))).symm
    · calc
        (∫ x : ℝ,
          (capWeightSqrt eta R x *
            ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                (x + c * z.1) -
              (W z).1 (x + c * z.1))) ^ 2) =
            ∫ x : ℝ, capWeight eta R x *
              |(wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                  (x + c * z.1) -
                (W z).1 (x + c * z.1)| ^ 2 := by
          apply integral_congr_ae
          exact ae_of_all _ (fun x =>
            capWeightSqrt_mul_sq_eq eta R x
              ((wholeLineCauchyBUCMildPicardFrom p hM hT u₀₂ W n z).1
                (x + c * z.1) - (W z).1 (x + c * z.1)))
        _ ≤ Bz ^ 2 := hraw.2
  have hlimit :=
    exists_capWeighted_mildFixedPoint_differenceL2_of_picard_uniform
      p hM hT heta hBz u₀₂ hsmall W z
      (fun n => by
        simpa only [wholeLineCauchyBUCMildPicardFrom] using
          (hpicard_energy n).1)
      (fun n => by
        simpa only [wholeLineCauchyBUCMildPicardFrom] using
          (hpicard_energy n).2)
  simpa only [Bz, hBdef] using hlimit
/-- Monotone cap exhaustion upgrades the finite-cap damped estimate to the
exact exponential weight, quantitatively and at every slice of the restart
window. -/
theorem coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_and_integral_le_damped
    (p : CMParams) {M T eta c B₀ lambda : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (heta : 0 < eta)
    (heta_one : eta < 1) (hB₀ : 0 ≤ B₀) (hlambda : 0 < lambda)
    (hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1)
    (u₀₂ u₀₁ : WholeLineBUC) (W : WholeLineBUCTrajectory T)
    (hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT u₀₁) W)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2))
    (hdata_energy : (∫ y : ℝ, Real.exp (2 * eta * y) *
      |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2)
    (z : Set.Icc (0 : ℝ) T) :
    Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1)| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
            (x + c * z.1) -
          (W z).1 (x + c * z.1)| ^ 2) ≤
        (capMildDampedBallRadius p M T eta c B₀ lambda *
          Real.exp (lambda * z.1)) ^ 2 := by
  let D : ℝ := capMildDampedBallRadius p M T eta c B₀ lambda
  let Bz : ℝ := D * Real.exp (lambda * z.1)
  have hD : 0 ≤ D := by
    dsimp only [D, capMildDampedBallRadius]
    have hG : 0 ≤ capMildGrowthBound eta c T := by
      unfold capMildGrowthBound
      exact (Real.exp_pos _).le
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hG) hB₀)
      (sub_nonneg.mpr hq.le)
  have hBz : 0 ≤ Bz := by
    dsimp only [Bz]
    exact mul_nonneg hD (Real.exp_nonneg _)
  let w : ℝ → ℝ := fun x =>
    (wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1
        (x + c * z.1) -
      (W z).1 (x + c * z.1)
  have hw : Continuous w := by
    dsimp only [w]
    exact ((wholeLineCauchyBUCMildFixedPoint p hM hT u₀₂ hsmall z).1.continuous.comp
      (continuous_id.add continuous_const)).sub
        ((W z).1.continuous.comp (continuous_id.add continuous_const))
  have hdata_cont : Continuous (fun y : ℝ => u₀₂.1 y - u₀₁.1 y) :=
    u₀₂.1.continuous.sub u₀₁.1.continuous
  have hcap_rep : ∀ n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (n : ℝ) x * w x) ∧ ‖Z‖ ≤ Bz := by
    intro n
    have hdata_cap : Integrable (fun y : ℝ =>
        capWeight eta (n : ℝ) y * |u₀₂.1 y - u₀₁.1 y| ^ 2) :=
      capWeight_mul_sq_integrable_of_full hdata_cont hdata_full
    have hdata_cap_energy :
        (∫ y : ℝ, capWeight eta (n : ℝ) y *
          |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤ B₀ ^ 2 := by
      calc
        (∫ y : ℝ, capWeight eta (n : ℝ) y *
            |u₀₂.1 y - u₀₁.1 y| ^ 2) ≤
            ∫ y : ℝ, Real.exp (2 * eta * y) *
              |u₀₂.1 y - u₀₁.1 y| ^ 2 := by
          apply integral_mono hdata_cap hdata_full
          intro y
          exact mul_le_mul_of_nonneg_right
            (capWeight_le_full eta (n : ℝ) y) (sq_nonneg _)
        _ ≤ B₀ ^ 2 := hdata_energy
    simpa only [w, Bz, D] using
      exists_capWeighted_coMoving_mildFixedPoint_differenceL2_le_damped
        p hM hT heta.le heta_one hB₀ hlambda hq u₀₂ u₀₁ W hfixed
          hsmall hdata_cont.measurable hdata_cap hdata_cap_energy z
  have hcap_int : ∀ n : ℕ,
      Integrable (fun x : ℝ => capWeight eta (n : ℝ) x * |w x| ^ 2) := by
    intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hcap_rep n
    exact (capEnergy_of_wholeLineRealL2_rep hBz Z hZrep hZnorm).1
  have hcap_bound : ∀ n : ℕ,
      (∫ x : ℝ, capWeight eta (n : ℝ) x * |w x| ^ 2) ≤ Bz ^ 2 := by
    intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hcap_rep n
    exact (capEnergy_of_wholeLineRealL2_rep hBz Z hZrep hZnorm).2
  have hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |w x| ^ 2) :=
    fullWeightedL2_integrable_of_uniform_cap
      (C := Bz ^ 2) heta hw hcap_int hcap_bound
  change Integrable (fun x : ℝ => Real.exp (2 * eta * x) * |w x| ^ 2) ∧
    (∫ x : ℝ, Real.exp (2 * eta * x) * |w x| ^ 2) ≤ Bz ^ 2
  refine ⟨hfull, ?_⟩
  exact le_of_tendsto (tentEnergy_mono_limit heta hw hfull)
    (Eventually.of_forall hcap_bound)
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set Function
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniform cap-`L²` representatives for a sequence of raw quotients pass to
the continuous pointwise limit with the same norm bound. -/
theorem exists_capWeighted_rawDQLimitL2_of_uniform_representatives
    {eta R B : ℝ} {w q : ℝ → ℝ} {step : ℕ → ℝ}
    (hB : 0 ≤ B) (hw : Continuous w) (hq : Continuous q)
    (hconv : ∀ x, Tendsto
      (fun n => rawSpatialDifferenceQuotient eta (step n) w x)
      atTop (𝓝 (q x)))
    (hrep : ∀ n, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x => capWeightSqrt eta R x *
        rawSpatialDifferenceQuotient eta (step n) w x) ∧
      ‖Z‖ ≤ B) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x * q x) ∧
      ‖Z‖ ≤ B := by
  let G : ℕ → ℝ → ℝ := fun n x => capWeightSqrt eta R x *
    rawSpatialDifferenceQuotient eta (step n) w x
  let f : ℝ → ℝ := fun x => capWeightSqrt eta R x * q x
  have hraw_cont : ∀ n,
      Continuous (rawSpatialDifferenceQuotient eta (step n) w) := by
    intro n
    unfold rawSpatialDifferenceQuotient spatialDifferenceQuotient
    fun_prop
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    exact ((capWeightSqrt_continuous eta R).mul
      (hraw_cont n)).aestronglyMeasurable
  have hG_sq : ∀ n, Integrable (fun x : ℝ => G n x ^ 2) volume := by
    intro n
    obtain ⟨Z, hZrep, _hZnorm⟩ := hrep n
    have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
      (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
    refine hZsq.congr ?_
    filter_upwards [hZrep] with x hx
    rw [hx]
  have hG_bound : ∀ n, (∫ x : ℝ, G n x ^ 2) ≤ B ^ 2 := by
    intro n
    obtain ⟨Z, hZrep, hZnorm⟩ := hrep n
    have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
      Z Z hZrep hZrep
    rw [real_inner_self_eq_norm_sq] at hinner
    have hEq : (∫ x : ℝ, G n x ^ 2) = ‖Z‖ ^ 2 := by
      simpa only [G, pow_two] using hinner
    rw [hEq]
    exact (sq_le_sq₀ (norm_nonneg Z) hB).2 hZnorm
  have hGconv : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
    intro x
    exact tendsto_const_nhds.mul (hconv x)
  have hfatou := integrable_sq_of_pointwise_tendsto_of_uniform_integral_le
    hG_meas hG_sq hG_bound hGconv
  have hf_meas : AEStronglyMeasurable f volume :=
    ((capWeightSqrt_continuous eta R).mul hq).aestronglyMeasurable
  let Z := wholeLineRealL2OfSqIntegrable f hf_meas hfatou.1
  refine ⟨Z, wholeLineRealL2OfSqIntegrable_coe_ae
    f hf_meas hfatou.1, ?_⟩
  have hnormsq : ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 :=
    wholeLineRealL2OfSqIntegrable_norm_sq f hf_meas hfatou.1
  have hsq : ‖Z‖ ^ 2 ≤ B ^ 2 := hnormsq.le.trans hfatou.2
  dsimp only [f] at *
  exact (sq_le_sq₀ (norm_nonneg Z) hB).mp hsq
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniform fixed-cap raw-difference-quotient estimates pass to the actual
raw derivative bracket. -/
theorem exists_capWeighted_rawPopulationXL2_of_uniform_rawDQ
    {eta R B c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hB : 0 ≤ B)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hU1 : ContDiff ℝ 1 U)
    (hrep : ∀ n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          rawSpatialDifferenceQuotient eta
            ((1 : ℝ) / (n + 1))
            (fun y => coMovingPath c u t y - U y) x) ∧
      ‖Z‖ ≤ B) :
    ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta R x *
          rawPopulationX eta (coMovingPath c u) U t x) ∧
      ‖Z‖ ≤ B := by
  have hw : Continuous (fun y => coMovingPath c u t y - U y) :=
    hu1.continuous.sub hU1.continuous
  have hdu : Continuous (deriv (coMovingPath c u t)) :=
    hu1.continuous_deriv (by norm_num)
  have hdU : Continuous (deriv U) :=
    hU1.continuous_deriv (by norm_num)
  have hraw : Continuous
      (rawPopulationX eta (coMovingPath c u) U t) := by
    unfold rawPopulationX
    exact (continuous_const.mul (hu1.continuous.sub hU1.continuous)).add
      (hdu.sub hdU)
  have hstep : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop
      (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0))
    · filter_upwards with n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact one_div_ne_zero (ne_of_gt hn)
  refine exists_capWeighted_rawDQLimitL2_of_uniform_representatives
    (eta := eta) (R := R) (B := B)
    (w := fun y => coMovingPath c u t y - U y)
    (q := rawPopulationX eta (coMovingPath c u) U t)
    (step := fun n : ℕ => (1 : ℝ) / (n + 1))
    hB hw hraw ?_ hrep
  intro x
  have hderiv :=
    ((hu1.differentiable (by norm_num) x).hasDerivAt.sub
      (hU1.differentiable (by norm_num) x).hasDerivAt)
  have hlim := rawSpatialDifferenceQuotient_tendsto
    (eta := eta) hderiv
  exact hlim.comp hstep
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A bound uniform in cap radius and canonical nonzero quotient step gives
both exact-weight gradient integrability and the same squared numerical
budget. -/
theorem weightedPopulationX_data_of_uniform_rawDQ
    {eta B c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (heta : 0 < eta) (hB : 0 ≤ B)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hU1 : ContDiff ℝ 1 U)
    (hrep : ∀ N n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (N : ℝ) x *
          rawSpatialDifferenceQuotient eta
            ((1 : ℝ) / (n + 1))
            (fun y => coMovingPath c u t y - U y) x) ∧
      ‖Z‖ ≤ B) :
    Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U t x ^ 2)
      volume ∧
      (∫ x : ℝ,
        weightedPopulationX eta (coMovingPath c u) U t x ^ 2) ≤
        B ^ 2 := by
  let raw : ℝ → ℝ :=
    rawPopulationX eta (coMovingPath c u) U t
  have hdu : Continuous (deriv (coMovingPath c u t)) :=
    hu1.continuous_deriv (by norm_num)
  have hdU : Continuous (deriv U) :=
    hU1.continuous_deriv (by norm_num)
  have hraw : Continuous raw := by
    dsimp only [raw]
    unfold rawPopulationX
    exact (continuous_const.mul (hu1.continuous.sub hU1.continuous)).add
      (hdu.sub hdU)
  have hcap : ∀ N : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (N : ℝ) x * raw x) ∧ ‖Z‖ ≤ B := by
    intro N
    simpa only [raw] using
      (exists_capWeighted_rawPopulationXL2_of_uniform_rawDQ
        hB hu1 hU1 (hrep N))
  have hcap_int : ∀ N : ℕ, Integrable (fun x : ℝ =>
      capWeight eta (N : ℝ) x * |raw x| ^ 2) := by
    intro N
    obtain ⟨Z, hZrep, hZnorm⟩ := hcap N
    exact (capEnergy_of_wholeLineRealL2_rep hB Z hZrep hZnorm).1
  have hcap_le : ∀ N : ℕ,
      (∫ x : ℝ, capWeight eta (N : ℝ) x * |raw x| ^ 2) ≤ B ^ 2 := by
    intro N
    obtain ⟨Z, hZrep, hZnorm⟩ := hcap N
    exact (capEnergy_of_wholeLineRealL2_rep hB Z hZrep hZnorm).2
  have hfull : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |raw x| ^ 2) :=
    fullWeightedL2_integrable_of_uniform_cap
      (C := B ^ 2) heta hraw hcap_int hcap_le
  have hfull_le :
      (∫ x : ℝ, Real.exp (2 * eta * x) * |raw x| ^ 2) ≤ B ^ 2 :=
    le_of_tendsto (tentEnergy_mono_limit heta hraw hfull)
      (Eventually.of_forall hcap_le)
  constructor
  · refine hfull.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [weightedPopulationX_eq_exp_mul_rawPopulationX]
    dsimp only [raw]
    rw [mul_pow, sq_abs]
    have hexp : Real.exp (2 * eta * x) = Real.exp (eta * x) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
  · calc
      (∫ x : ℝ,
          weightedPopulationX eta (coMovingPath c u) U t x ^ 2) =
          ∫ x : ℝ, Real.exp (2 * eta * x) * |raw x| ^ 2 := by
        apply integral_congr_ae
        filter_upwards with x
        rw [weightedPopulationX_eq_exp_mul_rawPopulationX]
        dsimp only [raw]
        rw [mul_pow, sq_abs]
        have hexp : Real.exp (2 * eta * x) =
            Real.exp (eta * x) ^ 2 := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        rw [hexp]
      _ ≤ B ^ 2 := hfull_le
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Constant time extension commutes with a fixed spatial translation. -/
theorem wholeLineBUCTrajectoryExtend_spatialTranslate
    {T s d : ℝ} (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T) :
    wholeLineBUCTrajectoryExtend hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d (wholeLineBUCTrajectoryExtend hT U s) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  rfl
/-- The totalized modified heat flow commutes with spatial translation. -/
theorem wholeLineCauchyHeatBUCTotal_spatialTranslate
    (t d : ℝ) (u : WholeLineBUC) :
    wholeLineCauchyHeatBUCTotal t (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d (wholeLineCauchyHeatBUCTotal t u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  by_cases ht : 0 < t
  · simp only [wholeLineCauchyHeatBUCTotal, dif_pos ht,
      wholeLineCauchyHeatBUC_apply, wholeLineBUCTranslate_apply]
    exact (wholeLineCauchyHeatOp_eval_shift_eq_input_shift t d u.1 x).symm
  · simp [wholeLineCauchyHeatBUCTotal, ht]
/-- The totalized modified heat-gradient flow commutes with spatial
translation. -/
theorem wholeLineCauchyHeatGradientBUCTotal_spatialTranslate
    (t d : ℝ) (u : WholeLineBUC) :
    wholeLineCauchyHeatGradientBUCTotal t (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d (wholeLineCauchyHeatGradientBUCTotal t u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  by_cases ht : 0 < t
  · simp only [wholeLineCauchyHeatGradientBUCTotal, dif_pos ht,
      wholeLineCauchyHeatGradientBUC_apply, wholeLineBUCTranslate_apply]
    exact (wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift t d u.1 x).symm
  · simp [wholeLineCauchyHeatGradientBUCTotal, ht,
      wholeLineBUCTranslate_apply]
/-- The truncated chemotactic flux commutes with spatial translation. -/
theorem wholeLineCauchyTruncatedFluxBUC_spatialTranslate
    (p : CMParams) {M d : ℝ} (hM : 0 ≤ M) (u : WholeLineBUC) :
    wholeLineCauchyTruncatedFluxBUC p M hM
        (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d
        (wholeLineCauchyTruncatedFluxBUC p M hM u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [wholeLineCauchyTruncatedFluxBUC_apply,
    wholeLineBUCTranslate_apply]
  exact (wholeLineCauchyTruncatedFlux_comp_add_const p hM
            (WholeLineBUC.isCUnifBdd u) d x).symm
/-- The truncated shifted reaction commutes with spatial translation. -/
theorem wholeLineCauchyTruncatedReactionBUC_spatialTranslate
    (p : CMParams) {M d : ℝ} (hM : 0 ≤ M) (u : WholeLineBUC) :
    wholeLineCauchyTruncatedReactionBUC p M hM
        (wholeLineBUCTranslate d u) =
      wholeLineBUCTranslate d
        (wholeLineCauchyTruncatedReactionBUC p M hM u) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  simp only [wholeLineCauchyTruncatedReactionBUC_apply,
    wholeLineBUCTranslate_apply]
  rfl
/-- The compact-trajectory flux source commutes with a fixed spatial
translation. -/
theorem wholeLineCauchyFluxSourceTrajectory_spatialTranslate
    (p : CMParams) {M T d s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyFluxSourceTrajectory p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d
        (wholeLineCauchyFluxSourceTrajectory p hM hT U s) := by
  unfold wholeLineCauchyFluxSourceTrajectory
  rw [wholeLineBUCTrajectoryExtend_spatialTranslate]
  exact wholeLineCauchyTruncatedFluxBUC_spatialTranslate p hM _
/-- The compact-trajectory reaction source commutes with a fixed spatial
translation. -/
theorem wholeLineCauchyReactionSourceTrajectory_spatialTranslate
    (p : CMParams) {M T d s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyReactionSourceTrajectory p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) s =
      wholeLineBUCTranslate d
        (wholeLineCauchyReactionSourceTrajectory p hM hT U s) := by
  unfold wholeLineCauchyReactionSourceTrajectory
  rw [wholeLineBUCTrajectoryExtend_spatialTranslate]
  exact wholeLineCauchyTruncatedReactionBUC_spatialTranslate p hM _
/-- The gradient Duhamel integrand is spatially translation covariant. -/
theorem wholeLineCauchyGradientBUCIntegrand_spatialTranslate
    (p : CMParams) {M T d t s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyGradientBUCIntegrand p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t s =
      wholeLineBUCTranslate d
        (wholeLineCauchyGradientBUCIntegrand p hM hT U t s) := by
  unfold wholeLineCauchyGradientBUCIntegrand
  rw [wholeLineCauchyFluxSourceTrajectory_spatialTranslate]
  exact wholeLineCauchyHeatGradientBUCTotal_spatialTranslate _ _ _
/-- The value Duhamel integrand is spatially translation covariant. -/
theorem wholeLineCauchyValueBUCIntegrand_spatialTranslate
    (p : CMParams) {M T d t s : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyValueBUCIntegrand p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t s =
      wholeLineBUCTranslate d
        (wholeLineCauchyValueBUCIntegrand p hM hT U t s) := by
  unfold wholeLineCauchyValueBUCIntegrand
  rw [wholeLineCauchyReactionSourceTrajectory_spatialTranslate]
  exact wholeLineCauchyHeatBUCTotal_spatialTranslate _ _ _
/-- A fixed BUC translation commutes with Bochner interval integration. -/
theorem wholeLineBUCTranslate_intervalIntegral
    {a b d : ℝ} {F : ℝ → WholeLineBUC}
    (hF : IntervalIntegrable F volume a b) :
    wholeLineBUCTranslate d (∫ s in a..b, F s) =
      ∫ s in a..b, wholeLineBUCTranslate d (F s) := by
  have hcomm :
      (∫ s in a..b, wholeLineBUCTranslateCLM d (F s)) =
        wholeLineBUCTranslateCLM d (∫ s in a..b, F s) :=
    @ContinuousLinearMap.intervalIntegral_comp_comm
      ℝ WholeLineBUC WholeLineBUC
      WholeLineBUC.normedAddCommGroup inferInstance
      a b volume F
      inferInstance inferInstance WholeLineBUC.normedAddCommGroup
      inferInstance inferInstance
      wholeLineBUCMetricCompleteSpace wholeLineBUCMetricCompleteSpace
      (wholeLineBUCTranslateCLM d) hF
  simpa only [wholeLineBUCTranslateCLM_apply] using hcomm.symm
/-- The gradient Duhamel leg commutes with a fixed spatial translation. -/
theorem wholeLineCauchyGradientDuhamelBUC_spatialTranslate
    (p : CMParams) {M T d t : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (ht : 0 ≤ t) :
    wholeLineCauchyGradientDuhamelBUC p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t =
      wholeLineBUCTranslate d
        (wholeLineCauchyGradientDuhamelBUC p hM hT U t) := by
  unfold wholeLineCauchyGradientDuhamelBUC
  rw [wholeLineBUCTranslate_intervalIntegral
    (wholeLineCauchyGradientBUCIntegrand_intervalIntegrable
      p hM hT U ht)]
  apply intervalIntegral.integral_congr
  intro s _
  exact wholeLineCauchyGradientBUCIntegrand_spatialTranslate
    p hM hT U
/-- The value Duhamel leg commutes with a fixed spatial translation. -/
theorem wholeLineCauchyValueDuhamelBUC_spatialTranslate
    (p : CMParams) {M T d t : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (ht : 0 ≤ t) :
    wholeLineCauchyValueDuhamelBUC p hM hT
        (wholeLineBUCTrajectorySpatialTranslate hT d U) t =
      wholeLineBUCTranslate d
        (wholeLineCauchyValueDuhamelBUC p hM hT U t) := by
  unfold wholeLineCauchyValueDuhamelBUC
  rw [wholeLineBUCTranslate_intervalIntegral
    (wholeLineCauchyValueBUCIntegrand_intervalIntegrable
      p hM hT U ht)]
  apply intervalIntegral.integral_congr
  intro s _
  exact wholeLineCauchyValueBUCIntegrand_spatialTranslate
    p hM hT U
/-- The full truncated BUC mild map is covariant under a fixed spatial
translation of both datum and trajectory. -/
theorem wholeLineCauchyBUCMildMap_spatialTranslate
    (p : CMParams) {M T d : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC) (U : WholeLineBUCTrajectory T) :
    wholeLineCauchyBUCMildMap p hM hT (wholeLineBUCTranslate d u₀)
        (wholeLineBUCTrajectorySpatialTranslate hT d U) =
      wholeLineBUCTrajectorySpatialTranslate hT d
        (wholeLineCauchyBUCMildMap p hM hT u₀ U) := by
  apply ContinuousMap.ext
  intro z
  simp only [wholeLineCauchyBUCMildMap_apply]
  rw [wholeLineCauchyHeatBUCTotal_spatialTranslate]
  rw [wholeLineCauchyGradientDuhamelBUC_spatialTranslate
    p hM hT U z.2.1]
  rw [wholeLineCauchyValueDuhamelBUC_spatialTranslate
    p hM hT U z.2.1]
  change
    wholeLineBUCTranslate d (wholeLineCauchyHeatBUCTotal z.1 u₀) +
          (-p.χ) • wholeLineBUCTranslate d
            (wholeLineCauchyGradientDuhamelBUC p hM hT U z.1) +
        wholeLineBUCTranslate d
          (wholeLineCauchyValueDuhamelBUC p hM hT U z.1) =
      wholeLineBUCTranslate d
        (wholeLineCauchyHeatBUCTotal z.1 u₀ +
            (-p.χ) • wholeLineCauchyGradientDuhamelBUC p hM hT U z.1 +
          wholeLineCauchyValueDuhamelBUC p hM hT U z.1)
  rw [wholeLineBUCTranslate_add, wholeLineBUCTranslate_add,
    wholeLineBUCTranslate_smul]
/-- Spatial covariance of the canonical Banach fixed point. -/
theorem wholeLineCauchyBUCMildFixedPoint_spatialTranslate
    (p : CMParams) {M T d : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1) :
    wholeLineCauchyBUCMildFixedPoint p hM hT
        (wholeLineBUCTranslate d u₀) hsmall =
      wholeLineBUCTrajectorySpatialTranslate hT d
        (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) := by
  let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let V := wholeLineBUCTrajectorySpatialTranslate hT d U
  have hVfix : IsFixedPt
      (wholeLineCauchyBUCMildMap p hM hT (wholeLineBUCTranslate d u₀)) V := by
    change wholeLineCauchyBUCMildMap p hM hT
        (wholeLineBUCTranslate d u₀) V = V
    rw [show wholeLineCauchyBUCMildMap p hM hT
        (wholeLineBUCTranslate d u₀) V =
          wholeLineBUCTrajectorySpatialTranslate hT d
            (wholeLineCauchyBUCMildMap p hM hT u₀ U) by
      simpa only [U, V] using
        wholeLineCauchyBUCMildMap_spatialTranslate p hM hT u₀ U]
    rw [show wholeLineCauchyBUCMildMap p hM hT u₀ U = U by
      exact wholeLineCauchyBUCMildFixedPoint_isFixedPt
        p hM hT u₀ hsmall]
  have hcanon := wholeLineCauchyBUCMildFixedPoint_isFixedPt
    p hM hT (wholeLineBUCTranslate d u₀) hsmall
  exact (wholeLineCauchyBUCMildMap_contracting p hM hT
    (wholeLineBUCTranslate d u₀) hsmall).fixedPoint_unique'
      hcanon hVfix
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The population component of a regular traveling wave is `C²`; the
wave equation realizes its second derivative as a continuous lower-order
expression. -/
theorem TravelingWaveRegularity.U_contDiff_two
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hTW : IsTravelingWave p c U V) :
    ContDiff ℝ 2 U := by
  have hUdiff : Differentiable ℝ U := hreg.U_diff
  have hVdiff : Differentiable ℝ V := hreg.V_diff
  have hVderivDiff : Differentiable ℝ (deriv V) := hreg.V_deriv_diff
  have hVxcont : Continuous (deriv V) := hVderivDiff.continuous
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hTW.U_pos x).le
  have hsecondEq : deriv (deriv U) = fun x =>
      -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) * deriv U x +
        (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)) := by
    funext x
    have hchem := wave_chemotaxis_deriv_expand p (hreg.U_diff x)
      (hreg.V_deriv_diff x) (hU0 x)
      (by have := hTW.ode_V x; linarith)
    have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hode := hTW.ode_U x
    rw [hchem, hiD2] at hode
    linarith
  have hpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m - 1))
  have hpowm : Continuous (fun x => (U x) ^ p.m) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m))
  have hpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ))
  have hpowalpha : Continuous (fun x => (U x) ^ p.α) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hα] : 0 ≤ p.α))
  have hsecondCont : Continuous (deriv (deriv U)) := by
    rw [hsecondEq]
    have hchemCoeff : Continuous (fun x =>
        p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      (((continuous_const.mul continuous_const).mul hpowm1).mul hVxcont)
    have hdrift : Continuous (fun x =>
        c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      continuous_const.sub hchemCoeff
    have hfirst : Continuous (fun x =>
        -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) *
          deriv U x) :=
      hdrift.neg.mul hreg.deriv_U_cont
    have hsignal : Continuous (fun x => V x - (U x) ^ p.γ) :=
      hVdiff.continuous.sub hpowgamma
    have hchem : Continuous (fun x =>
        p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (continuous_const.mul hpowm).mul hsignal
    have honeMinus : Continuous (fun x => 1 - (U x) ^ p.α) :=
      continuous_const.sub hpowalpha
    have hreaction : Continuous (fun x => U x * (1 - (U x) ^ p.α)) :=
      hreg.U_cont.mul honeMinus
    exact hfirst.add (hchem.sub hreaction)
  have hderivC1 : ContDiff ℝ 1 (deriv U) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hreg.deriv_U_diff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hUdiff, by simp, hderivC1⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem wholeLineCauchyGlobalTranslatedDatumIndex_zero
    (p : CMParams) (u₀ : WholeLineBUC) (c : ℝ) :
    wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c 0 = u₀ := by
  ext x
  simp [wholeLineCauchyGlobalTranslatedDatumIndex,
    wholeLineCauchyGlobalDatum]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise identification of the weighted population square with the
physical exponentially weighted error density. -/
theorem weightedPopulation_sq_eq_weighted_difference
    {eta t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ} :
    weightedPopulation eta u U t x ^ 2 =
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2 := by
  unfold weightedPopulation
  rw [mul_pow, sq_abs]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring
/-- Quantitative whole-line Agmon estimate for one exact-weight slice.  The
two numerical square budgets remain visible in the conclusion, so the same
constant can later be used on a whole time window. -/
theorem weightedDifference_pointwise_envelope_of_H1_budgets
    {eta t F G : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hW2 : Integrable (fun x =>
      weightedPopulation eta u U t x ^ 2))
    (hW2le : (∫ x, weightedPopulation eta u U t x ^ 2) ≤ F ^ 2)
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta u U t x ^ 2))
    (hWx2le : (∫ x, weightedPopulationX eta u U t x ^ 2) ≤ G ^ 2) :
    ∀ x, |u t x - U x| ≤
      Real.sqrt (2 * F ^ 2 + 2 * F * G) * Real.exp (-eta * x) := by
  let W : ℝ → ℝ := weightedPopulation eta u U t
  let Wx : ℝ → ℝ := weightedPopulationX eta u U t
  have hWcont : Continuous W := by
    dsimp only [W]
    unfold weightedPopulation
    fun_prop
  have hWxcont : Continuous Wx := by
    dsimp only [Wx]
    exact weightedPopulationX_continuous hu2 hU2
  have hderiv : ∀ x, HasDerivAt W (Wx x) x := by
    intro x
    dsimp only [W, Wx]
    exact weightedPopulation_space_hasDerivAt
      (hu2.differentiable (by norm_num) x)
      (hU2.differentiable (by norm_num) x)
  have hW2' : Integrable (fun x => W x ^ 2) := by
    simpa only [W] using hW2
  have hWx2' : Integrable (fun x => Wx x ^ 2) := by
    simpa only [Wx] using hWx2
  have hIW0 : 0 ≤ ∫ x, W x ^ 2 :=
    integral_nonneg (fun x => sq_nonneg (W x))
  have hIWx0 : 0 ≤ ∫ x, Wx x ^ 2 :=
    integral_nonneg (fun x => sq_nonneg (Wx x))
  have hsqrtW : Real.sqrt (∫ x, W x ^ 2) ≤ F := by
    calc
      Real.sqrt (∫ x, W x ^ 2) ≤ Real.sqrt (F ^ 2) :=
        Real.sqrt_le_sqrt (by simpa only [W] using hW2le)
      _ = F := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hF]
  have hsqrtWx : Real.sqrt (∫ x, Wx x ^ 2) ≤ G := by
    calc
      Real.sqrt (∫ x, Wx x ^ 2) ≤ Real.sqrt (G ^ 2) :=
        Real.sqrt_le_sqrt (by simpa only [Wx] using hWx2le)
      _ = G := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hG]
  have hK0 : 0 ≤ 2 * F ^ 2 + 2 * F * G := by positivity
  intro x
  have hraw := wholeLine_H1_sq_pointwise_le
    hWcont hWxcont hderiv hW2' hWx2' x
  have hprod :
      2 * Real.sqrt (∫ y, W y ^ 2) * Real.sqrt (∫ y, Wx y ^ 2) ≤
        2 * F * G := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hsqrtW (by norm_num)) hsqrtWx
      (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) hF)
  have hWsq : W x ^ 2 ≤ 2 * F ^ 2 + 2 * F * G := by
    calc
      W x ^ 2 ≤ 2 * (∫ y, W y ^ 2) +
          2 * Real.sqrt (∫ y, W y ^ 2) *
            Real.sqrt (∫ y, Wx y ^ 2) := hraw
      _ ≤ 2 * F ^ 2 + 2 * F * G :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (by simpa only [W] using hW2le) (by norm_num)) hprod
  have hWabs : |W x| ≤ Real.sqrt (2 * F ^ 2 + 2 * F * G) := by
    have hsqrtSq :
        Real.sqrt (2 * F ^ 2 + 2 * F * G) ^ 2 =
          2 * F ^ 2 + 2 * F * G := Real.sq_sqrt hK0
    nlinarith [sq_abs (W x), abs_nonneg (W x),
      Real.sqrt_nonneg (2 * F ^ 2 + 2 * F * G)]
  dsimp only [W] at hWabs
  rw [weightedPopulation, abs_mul,
    abs_of_pos (Real.exp_pos _)] at hWabs
  have hexp : Real.exp (-eta * x) * Real.exp (eta * x) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    |u t x - U x| = Real.exp (-eta * x) *
        (Real.exp (eta * x) * |u t x - U x|) := by
          rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (-eta * x) *
        Real.sqrt (2 * F ^ 2 + 2 * F * G) :=
      mul_le_mul_of_nonneg_left hWabs (Real.exp_pos _).le
    _ = Real.sqrt (2 * F ^ 2 + 2 * F * G) *
        Real.exp (-eta * x) := by ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The phase-normalized datum of segment `n` is exactly the global orbit at
the restart time `n * delta`, observed in the traveling coordinate. -/
theorem wholeLineCauchyGlobalTranslatedDatumIndex_eq_coMoving_step
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c : ℝ) (n : ℕ) :
    (wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 =
      coMovingPath c (wholeLineCauchyGlobalU p u₀)
        ((n : ℝ) * wholeLineCauchyGlobalStep p u₀) := by
  funext x
  let delta := wholeLineCauchyGlobalStep p u₀
  let t : ℝ := (n : ℝ) * delta
  have hdelta : 0 < delta := wholeLineCauchyGlobalStep_pos p u₀
  have htcell : t ∈ Set.Ico ((n : ℝ) * delta) (((n : ℝ) + 1) * delta) := by
    constructor
    · exact le_rfl
    · nlinarith
  have hglobal := wholeLineCauchyGlobalBUC_eq_next_on_cell
    p hregime u₀ hu₀ n (by simpa only [delta, t] using htcell)
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨le_rfl, (wholeLineCauchyGlobalSegmentTime_pos p u₀).le⟩
  have hext : wholeLineBUCTrajectoryExtend
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalSegment p u₀ n) 0 =
      wholeLineCauchyGlobalSegment p u₀ n ⟨0, hzero⟩ :=
    wholeLineBUCTrajectoryExtend_eq
      (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
      (wholeLineCauchyGlobalSegment p u₀ n) hzero
  have hinit : wholeLineCauchyGlobalSegment p u₀ n ⟨0, hzero⟩ =
      wholeLineCauchyGlobalDatum p u₀ n := by
    simpa only [wholeLineCauchyGlobalSegment] using
      (wholeLineCauchyBUCMildFixedPoint_initial p
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalDatum p u₀ n)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) hzero)
  have hglobalDatum :
      wholeLineCauchyGlobalBUC p u₀ t =
        wholeLineCauchyGlobalDatum p u₀ n := by
    calc
      wholeLineCauchyGlobalBUC p u₀ t =
          wholeLineBUCTrajectoryExtend
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
            (wholeLineCauchyGlobalSegment p u₀ n) 0 := by
        simpa only [t, delta, sub_self] using hglobal
      _ = wholeLineCauchyGlobalSegment p u₀ n ⟨0, hzero⟩ := hext
      _ = wholeLineCauchyGlobalDatum p u₀ n := hinit
  simp only [wholeLineCauchyGlobalTranslatedDatumIndex,
    wholeLineBUCTranslate_apply, coMovingPath, wholeLineCauchyGlobalU]
  rw [show (n : ℝ) * wholeLineCauchyGlobalStep p u₀ = t by rfl]
  rw [show c * ((n : ℝ) * wholeLineCauchyGlobalStep p u₀) = c * t by rfl]
  rw [hglobalDatum]
/-- Weighted convergence supplies one numerical `H0` radius for all
sufficiently late phase-normalized restart data.  This is the legitimate
uniform input for a late-window smoothing argument. -/
theorem eventually_translatedDatumIndex_fullWeightedL2_le_one
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {eta c : ℝ} {U : ℝ → ℝ}
    (hconv : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) U) :
    ∀ᶠ n in atTop,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 x -
          U x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n).1 x -
          U x| ^ 2) ≤ 1 := by
  let delta := wholeLineCauchyGlobalStep p u₀
  have hdelta : 0 < delta := wholeLineCauchyGlobalStep_pos p u₀
  have hseq : Tendsto (fun n : ℕ => (n : ℝ) * delta) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hdelta
  have hint : ∀ᶠ n : ℕ in atTop, Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) *
        |wholeLineCauchyGlobalU p u₀ ((n : ℝ) * delta)
          (x + c * ((n : ℝ) * delta)) - U x| ^ 2) :=
    hseq.eventually hconv.1
  have henergy : ∀ᶠ n : ℕ in atTop,
      coMovingWeightedL2Energy eta c (wholeLineCauchyGlobalU p u₀) U
        ((n : ℝ) * delta) < 1 :=
    hseq.eventually ((tendsto_order.1 hconv.2).2 1 zero_lt_one)
  filter_upwards [hint, henergy] with n hn hEn
  have heq := wholeLineCauchyGlobalTranslatedDatumIndex_eq_coMoving_step
    p hregime u₀ hu₀ c n
  constructor
  · simpa only [delta, heq, coMovingPath] using hn
  · have hEn' :
        (∫ x : ℝ, Real.exp (2 * eta * x) *
          |wholeLineCauchyGlobalU p u₀ ((n : ℝ) * delta)
            (x + c * ((n : ℝ) * delta)) - U x| ^ 2) < 1 := by
      simpa only [coMovingWeightedL2Energy] using hEn
    simpa only [delta, heq, coMovingPath] using hEn'.le
/-- Uniform-family form of the finite-horizon exact-weight `H0` estimate.
The artificial damping rate is selected before the datum index is
introduced, so one numerical radius works for the entire family. -/
theorem exists_common_fullWeighted_mildFixedPoint_wave_value_hypotheses_family
    (p : CMParams) {ι : Type*}
    {M T eta c B₀ D E Kflux FD B : ℝ}
    (hT : 0 ≤ T) (heta : 0 < eta) (heta_one : eta < 1)
    (hB₀ : 0 ≤ B₀)
    (datum : ι → WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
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
    (hgrad_int : ∀ t, 0 < t → ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 t)
    (hdata_full : ∀ i, Integrable (fun y : ℝ =>
      Real.exp (2 * eta * y) * |(datum i).1 y - Uw y| ^ 2))
    (hdata_energy : ∀ i, (∫ y : ℝ,
      Real.exp (2 * eta * y) * |(datum i).1 y - Uw y| ^ 2) ≤ B₀ ^ 2) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p
              (zero_le_one.trans
                ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
              hT (datum i) hsmall) s).1 (x + c * s) - Uw x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p
              (zero_le_one.trans
                ((MChi_ge_one_of_travelingWave hTW hbound).trans hMChi))
              hT (datum i) hsmall) s).1 (x + c * s) - Uw x| ^ 2) ≤ F ^ 2 := by
  have hM1 : 1 ≤ M :=
    (MChi_ge_one_of_travelingWave hTW hbound).trans hMChi
  have hM : 0 ≤ M := zero_le_one.trans hM1
  let hUunif : UniformContinuous Uw :=
    travelingWave_U_uniformContinuous hTW hreg.U_cont
  let hUM : ∀ x, |Uw x| ≤ M := fun x => by
    rw [abs_of_pos (hTW.U_pos x)]
    exact (hbound.le_MChi x).trans hMChi
  let uW : WholeLineBUC :=
    wholeLineTranslatedProfileBUC Uw hUunif M hUM c 0
  let W : WholeLineBUCTrajectory T :=
    wholeLineTranslatedProfileTrajectoryFrom hT Uw hUunif M hUM c 0
  have hfixed : IsFixedPt (wholeLineCauchyBUCMildMap p hM hT uW) W := by
    simpa only [hUunif, hUM, uW, W] using
      (IsTravelingWave.translatedProfileTrajectoryFrom_isFixedPt
        p hTW hbound hreg hT hMChi
        hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int (a := 0))
  let C : ℝ := capMildKernelCommonConstant p M eta c T
  rcases exists_pos_capMildDampedKernelMass_lt_one C with
    ⟨lambda, hlambda, hqC⟩
  have hq : Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda < 1 := by
    simpa only [C] using hqC
  let D₀ : ℝ := capMildDampedBallRadius p M T eta c B₀ lambda
  let F : ℝ := D₀ * Real.exp (lambda * T)
  have hD₀ : 0 ≤ D₀ := by
    dsimp only [D₀, capMildDampedBallRadius]
    have hG : 0 ≤ capMildGrowthBound eta c T := by
      unfold capMildGrowthBound
      exact (Real.exp_pos _).le
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hG) hB₀)
      (sub_nonneg.mpr hq.le)
  have hF : 0 ≤ F := by
    exact mul_nonneg hD₀ (Real.exp_nonneg _)
  refine ⟨F, hF, ?_⟩
  intro i s hs
  let z : Set.Icc (0 : ℝ) T := ⟨s, hs⟩
  have hdata_full' : Integrable (fun y : ℝ =>
      Real.exp (2 * eta * y) * |(datum i).1 y - uW.1 y| ^ 2) := by
    simpa only [uW, wholeLineTranslatedProfileBUC_apply, mul_zero, sub_zero]
      using hdata_full i
  have hdata_energy' : (∫ y : ℝ,
      Real.exp (2 * eta * y) * |(datum i).1 y - uW.1 y| ^ 2) ≤ B₀ ^ 2 := by
    simpa only [uW, wholeLineTranslatedProfileBUC_apply, mul_zero, sub_zero]
      using hdata_energy i
  have hz :=
    coMoving_mildFixedPoint_difference_fullWeightedL2_integrable_and_integral_le_damped
      p hM hT heta heta_one hB₀ hlambda hq (datum i) uW W hfixed
        hsmall hdata_full' hdata_energy' z
  have hext : wholeLineBUCTrajectoryExtend hT
      (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall) s =
      wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall z :=
    wholeLineBUCTrajectoryExtend_eq hT _ hs
  have hWshift : ∀ x, (W z).1 (x + c * s) = Uw x := by
    intro x
    dsimp only [W, wholeLineTranslatedProfileTrajectoryFrom_apply, z]
    congr 1
    ring
  constructor
  · simpa only [z, hext, hWshift] using hz.1
  · have hexp : Real.exp (lambda * s) ≤ Real.exp (lambda * T) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hs.2 hlambda.le
    have hDF : D₀ * Real.exp (lambda * s) ≤ F := by
      exact mul_le_mul_of_nonneg_left hexp hD₀
    have hsq : (D₀ * Real.exp (lambda * s)) ^ 2 ≤ F ^ 2 :=
      (sq_le_sq₀
        (mul_nonneg hD₀ (Real.exp_nonneg _)) hF).2 hDF
    simpa only [z, hext, hWshift, D₀] using hz.2.trans hsq
/-- Quantitative exact-weight `H¹` data for an arbitrary family of
canonical fixed points.  The common raw-DQ Henry radius is selected before
the family index, so the resulting gradient budget is genuinely uniform. -/
theorem
    exists_common_uniform_window_weightedPopulationX_data_mildFixedPoint_wave_family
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ tau ∈ Set.Icc a b,
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) Uw tau x ^ 2) ∧
      (∫ x : ℝ,
        weightedPopulationX eta (coMovingPath c u) Uw tau x ^ 2) ≤
        C ^ 2 := by
  obtain ⟨C, hC, hrep⟩ :=
    exists_common_uniform_window_rawDQ_representatives_mildFixedPoint_wave_family
      p hM hT ha hbT hBlog heta heta_one hF datum hsmall hstrip
        hTW hbound hreg hMChi hlog hD hFD hB hUd hUdd hUddcont
        hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int hfull
  refine ⟨C, hC, ?_⟩
  intro i tau htau
  dsimp only
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  have htau0 : 0 < tau := ha.trans_le htau.1
  have htauT : tau ≤ T := htau.2.trans hbT
  let ztau : Set.Icc (0 : ℝ) T := ⟨tau, htau0.le, htauT⟩
  have hwindow : ∀ s ∈ Set.Icc (tau / 2) tau, ∀ x,
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x ∈
        Set.Icc (0 : ℝ) M := by
    intro s hs x
    have hsT : s ∈ Set.Icc (0 : ℝ) T := by
      constructor
      · exact (half_pos htau0).le.trans hs.1
      · exact hs.2.trans htauT
    rw [wholeLineBUCTrajectoryExtend_eq hT Traj hsT]
    exact hstrip i ⟨s, hsT⟩ x
  have hslice2 : ContDiff ℝ 2 (fun x => (Traj ztau).1 x) := by
    exact wholeLineCauchyBUCMildFixedPoint_slice_contDiff_two_positive
      (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
      p hM hT (datum i) hsmall ztau htau0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hwindow
  have hext : wholeLineBUCTrajectoryExtend hT Traj tau = Traj ztau :=
    wholeLineBUCTrajectoryExtend_eq hT Traj ztau.2
  have hslice2ext : ContDiff ℝ 2
      (fun x => (wholeLineBUCTrajectoryExtend hT Traj tau).1 x) := by
    rw [hext]
    exact hslice2
  have hu1 : ContDiff ℝ 1 (coMovingPath c u tau) := by
    have hshift2 : ContDiff ℝ 2 (coMovingPath c u tau) := by
      exact ContDiff.two_shift hslice2ext (c * tau)
    exact hshift2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 Uw :=
    contDiff_one_iff_deriv.2
      ⟨fun x => hreg.U_diff x, hreg.deriv_U_cont⟩
  simpa only [u, Traj, coMovingPath] using
    (weightedPopulationX_data_of_uniform_rawDQ
      heta hC hu1 hU1 (hrep i tau htau))
/-- A convergent nonpositive-sensitivity global orbit has one exact-weight
`H0/H1` numerical budget on every sufficiently late canonical restart
segment.  The local gradient window is the fixed interior interval
`[delta, 2*delta]`, hence it stays uniformly away from the singular restart
face. -/
theorem exists_eventual_common_weighted_H1_restart_window_chi_nonpos
    (p : CMParams) (hchi : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c D E Kflux FD B : ℝ}
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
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
    (hconv : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) Uw) :
    ∃ N : ℕ, ∃ F G : ℝ, 0 ≤ F ∧ 0 ≤ G ∧
      ∀ n : ℕ, N ≤ n →
        let datum := wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n
        let Traj := wholeLineCauchyBUCMildFixedPoint p
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le datum
          (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        let u : ℝ → ℝ → ℝ := fun s x =>
          (wholeLineBUCTrajectoryExtend
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1 x
        (∀ s ∈ Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀),
          Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
            |u s (x + c * s) - Uw x| ^ 2) ∧
          (∫ x : ℝ, Real.exp (2 * eta * x) *
            |u s (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) ∧
        (∀ s ∈ Set.Icc (wholeLineCauchyGlobalStep p u₀)
            (wholeLineCauchyGlobalSegmentTime p u₀),
          Integrable (fun x : ℝ =>
            weightedPopulationX eta (coMovingPath c u) Uw s x ^ 2) ∧
          (∫ x : ℝ,
            weightedPopulationX eta (coMovingPath c u) Uw s x ^ 2) ≤
              G ^ 2) := by
  let M := wholeLineCauchyGlobalClamp p u₀
  let T := wholeLineCauchyGlobalSegmentTime p u₀
  let a := wholeLineCauchyGlobalStep p u₀
  have hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi
  have hM : 0 ≤ M := by
    simpa only [M] using (wholeLineCauchyGlobalClamp_pos p u₀).le
  have hT : 0 ≤ T := by
    simpa only [T] using (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
  have ha : 0 < a := by
    simpa only [a] using wholeLineCauchyGlobalStep_pos p u₀
  have hMChi : MChi p ≤ M := by
    rw [MChi_eq_one_of_chi_nonpos p hchi]
    have hstable : 1 ≤ wholeLineCauchyStableCeiling p u₀ :=
      wholeLineCauchyStableCeiling_one_le hregime u₀
    unfold M wholeLineCauchyGlobalClamp
    linarith
  have hevent := eventually_translatedDatumIndex_fullWeightedL2_le_one
    p hregime u₀ hu₀ hconv
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  let ι := {n : ℕ // N ≤ n}
  let datum : ι → WholeLineBUC := fun n =>
    wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n.1
  have hdata_full : ∀ i : ι, Integrable (fun y : ℝ =>
      Real.exp (2 * eta * y) * |(datum i).1 y - Uw y| ^ 2) := by
    intro i
    exact (hN i.1 i.2).1
  have hdata_energy : ∀ i : ι, (∫ y : ℝ,
      Real.exp (2 * eta * y) * |(datum i).1 y - Uw y| ^ 2) ≤ (1 : ℝ) ^ 2 := by
    intro i
    simpa only [one_pow] using (hN i.1 i.2).2
  have hstrip : ∀ i : ι, ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) z).1 x ∈
        Set.Icc (0 : ℝ) M := by
    intro i z x
    let d : ℝ := c * ((i.1 : ℝ) * a)
    have htranslate : datum i = wholeLineBUCTranslate d
        (wholeLineCauchyGlobalDatum p u₀ i.1) := by
      rfl
    have hfp := wholeLineCauchyBUCMildFixedPoint_spatialTranslate
      (d := d) p hM hT (wholeLineCauchyGlobalDatum p u₀ i.1)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
    have heq : wholeLineCauchyBUCMildFixedPoint p hM hT (datum i)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) =
      wholeLineBUCTrajectorySpatialTranslate hT d
        (wholeLineCauchyGlobalSegment p u₀ i.1) := by
      rw [htranslate]
      simpa only [wholeLineCauchyGlobalSegment, M, T] using hfp
    rw [heq]
    simpa only [wholeLineBUCTrajectorySpatialTranslate_apply, M, T] using
      (wholeLineCauchyGlobalDatum_segment_bounds
        p hregime u₀ hu₀ i.1).2.1 z (x + d)
  obtain ⟨F, hF, hfull⟩ :=
    exists_common_fullWeighted_mildFixedPoint_wave_value_hypotheses_family
      (M := M) (T := T) (eta := eta) (c := c) (B₀ := 1)
      (D := D) (E := E) (Kflux := Kflux) (FD := FD) (B := B)
      p hT heta heta_one (by norm_num) datum
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        hTW hbound hreg hMChi hD hFD hB hUd hUdd hUddcont
        hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int
        hdata_full hdata_energy
  obtain ⟨G, hG, hgrad⟩ :=
    exists_common_uniform_window_weightedPopulationX_data_mildFixedPoint_wave_family
      (M := M) (T := T) (a := a) (b := T) (Blog := Blog)
      (eta := eta) (c := c) (F := F)
      (D := D) (E := E) (Kflux := Kflux) (FD := FD) (B := B)
      p hM hT ha le_rfl hBlog heta heta_one hF datum
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) hstrip
        hTW hbound hreg hMChi hlog hD hFD hB hUd hUdd hUddcont
        hflux hfluxd hflux_has hfluxd_cont hreact hreact_cont hgrad_int hfull
  refine ⟨N, F, G, hF, hG, ?_⟩
  intro n hn
  let i : ι := ⟨n, hn⟩
  have hfull_i := hfull i
  have hgrad_i := hgrad i
  simpa only [datum, i, M, T, a] using And.intro hfull_i hgrad_i
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Common exact-weight `H0/H1` budgets and a common physical height bound
give one scaled paper-trap constant for every member of an arbitrary family
of compact positive-time windows. -/
theorem exists_common_shifted_inTimeWaveTrapSet_of_uniform_weighted_H1_family
    {ι : Type*} {a b kappa eta S F G : ℝ}
    {q : ι → ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hkappa : 0 < kappa) (hkappaEta : kappa ≤ eta)
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (_hab : a ≤ b)
    (hqC : ∀ i, ∀ t ∈ Set.Icc a b, IsCUnifBdd (q i t))
    (hq0 : ∀ i, ∀ t ∈ Set.Icc a b, ∀ x, 0 ≤ q i t x)
    (hqS : ∀ i, ∀ t ∈ Set.Icc a b, ∀ x, q i t x ≤ S)
    (hq2 : ∀ i, ∀ t ∈ Set.Icc a b, ContDiff ℝ 2 (q i t))
    (hU2 : ContDiff ℝ 2 U)
    (hUexp : ∀ x, U x ≤ Real.exp (-kappa * x))
    (hW : ∀ i, ∀ t ∈ Set.Icc a b,
      Integrable (fun x => weightedPopulation eta (q i) U t x ^ 2) ∧
      (∫ x, weightedPopulation eta (q i) U t x ^ 2) ≤ F ^ 2)
    (hWx : ∀ i, ∀ t ∈ Set.Icc a b,
      Integrable (fun x => weightedPopulationX eta (q i) U t x ^ 2) ∧
      (∫ x, weightedPopulationX eta (q i) U t x ^ 2) ≤ G ^ 2) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ i,
      InTimeWaveTrapSet kappa Q (b - a) (fun s => q i (a + s)) := by
  let C := Real.sqrt (2 * F ^ 2 + 2 * F * G)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let Q : ℝ := max S (1 + C)
  have hQ : max S (1 + C) ≤ Q := le_rfl
  have hQone : 1 ≤ Q :=
    le_trans (by linarith : (1 : ℝ) ≤ 1 + C)
      (le_max_right S (1 + C))
  refine ⟨Q, hQone, ?_⟩
  intro i
  apply inTimeWaveTrapSet_of_uniform_bound_and_weighted_envelope
    hkappa hkappaEta hC hQ
  · intro s hs
    apply hqC i (a + s)
    constructor <;> linarith [hs.1, hs.2]
  · intro s hs x
    apply hq0 i (a + s)
    constructor <;> linarith [hs.1, hs.2]
  · intro s hs x
    apply hqS i (a + s)
    constructor <;> linarith [hs.1, hs.2]
  · exact hUexp
  · intro s hs x
    have ht : a + s ∈ Set.Icc a b := by
      constructor <;> linarith [hs.1, hs.2]
    exact weightedDifference_pointwise_envelope_of_H1_budgets
      hF hG (hq2 i (a + s) ht) hU2
        (hW i (a + s) ht).1 (hW i (a + s) ht).2
        (hWx i (a + s) ht).1 (hWx i (a + s) ht).2 x
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c D E Kflux FD B : ℝ}
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (hkappa : 0 < kappa c) (hkappaEta : kappa c ≤ eta)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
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
    (hconv : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) Uw) :
    ∃ N : ℕ, ∃ Q : ℝ, 1 ≤ Q ∧
      ∀ n : ℕ, N ≤ n →
        let datum := wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n
        let Traj := wholeLineCauchyBUCMildFixedPoint p
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le datum
          (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        let q : ℝ → ℝ → ℝ := fun s x =>
          (wholeLineBUCTrajectoryExtend
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1
              (x + c * s)
        InTimeWaveTrapSet (kappa c) Q
          (wholeLineCauchyGlobalStep p u₀)
          (fun s => q (wholeLineCauchyGlobalStep p u₀ + s)) := by
  let M := wholeLineCauchyGlobalClamp p u₀
  let T := wholeLineCauchyGlobalSegmentTime p u₀
  let a := wholeLineCauchyGlobalStep p u₀
  have hM : 0 ≤ M := by
    simpa only [M] using (wholeLineCauchyGlobalClamp_pos p u₀).le
  have hT : 0 ≤ T := by
    simpa only [T] using (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
  have ha : 0 < a := by
    simpa only [a] using wholeLineCauchyGlobalStep_pos p u₀
  have haT : a ≤ T := by
    dsimp only [a, T]
    rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
    linarith [wholeLineCauchyGlobalStep_pos p u₀]
  have hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hchi
  obtain ⟨N, F, G, hF, hG, hbudget⟩ :=
    exists_eventual_common_weighted_H1_restart_window_chi_nonpos
      p hchi u₀ hu₀ hBlog heta heta_one hTW hbound hreg hlog
        hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont
        hreact hreact_cont hgrad_int hconv
  let ι := {n : ℕ // N ≤ n}
  let datum : ι → WholeLineBUC := fun i =>
    wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c i.1
  let Traj : ι → WholeLineBUCTrajectory T := fun i =>
    wholeLineCauchyBUCMildFixedPoint p hM hT (datum i)
      (wholeLineCauchyGlobalSegmentTime_rate p u₀)
  let u : ι → ℝ → ℝ → ℝ := fun i s x =>
    (wholeLineBUCTrajectoryExtend hT (Traj i) s).1 x
  let q : ι → ℝ → ℝ → ℝ := fun i s x => u i s (x + c * s)
  have hstrip : ∀ i : ι, ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj i z).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro i z x
    let d : ℝ := c * ((i.1 : ℝ) * a)
    have htranslate : datum i = wholeLineBUCTranslate d
        (wholeLineCauchyGlobalDatum p u₀ i.1) := by
      rfl
    have hfp := wholeLineCauchyBUCMildFixedPoint_spatialTranslate
      (d := d) p hM hT (wholeLineCauchyGlobalDatum p u₀ i.1)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
    have heq : Traj i = wholeLineBUCTrajectorySpatialTranslate hT d
        (wholeLineCauchyGlobalSegment p u₀ i.1) := by
      dsimp only [Traj]
      rw [htranslate]
      simpa only [wholeLineCauchyGlobalSegment, M, T] using hfp
    rw [heq]
    simpa only [wholeLineBUCTrajectorySpatialTranslate_apply, M, T] using
      (wholeLineCauchyGlobalDatum_segment_bounds
        p hregime u₀ hu₀ i.1).2.1 z (x + d)
  have hsMem : ∀ s ∈ Set.Icc a T, s ∈ Set.Icc (0 : ℝ) T := by
    intro s hs
    exact ⟨ha.le.trans hs.1, hs.2⟩
  have hqC : ∀ i : ι, ∀ s ∈ Set.Icc a T, IsCUnifBdd (q i s) := by
    intro i s _hs
    dsimp only [q, coMovingPath, u]
    exact IsCUnifBdd.shift
      (WholeLineBUC.isCUnifBdd (wholeLineBUCTrajectoryExtend hT (Traj i) s))
      (c * s)
  have hq0 : ∀ i : ι, ∀ s ∈ Set.Icc a T, ∀ x, 0 ≤ q i s x := by
    intro i s hs x
    have hext : wholeLineBUCTrajectoryExtend hT (Traj i) s =
        Traj i ⟨s, hsMem s hs⟩ :=
      wholeLineBUCTrajectoryExtend_eq hT (Traj i) (hsMem s hs)
    simpa only [q, coMovingPath, u, hext] using
      (hstrip i ⟨s, hsMem s hs⟩ (x + c * s)).1
  have hqM : ∀ i : ι, ∀ s ∈ Set.Icc a T, ∀ x, q i s x ≤ M := by
    intro i s hs x
    have hext : wholeLineBUCTrajectoryExtend hT (Traj i) s =
        Traj i ⟨s, hsMem s hs⟩ :=
      wholeLineBUCTrajectoryExtend_eq hT (Traj i) (hsMem s hs)
    simpa only [q, coMovingPath, u, hext] using
      (hstrip i ⟨s, hsMem s hs⟩ (x + c * s)).2
  have hq2 : ∀ i : ι, ∀ s ∈ Set.Icc a T, ContDiff ℝ 2 (q i s) := by
    intro i s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0.le, hs.2⟩
    have hwindow : ∀ r ∈ Set.Icc (s / 2) s, ∀ x,
        (wholeLineBUCTrajectoryExtend hT (Traj i) r).1 x ∈
          Set.Icc (0 : ℝ) M := by
      intro r hr x
      have hrT : r ∈ Set.Icc (0 : ℝ) T :=
        ⟨(half_pos hs0).le.trans hr.1, hr.2.trans hs.2⟩
      rw [wholeLineBUCTrajectoryExtend_eq hT (Traj i) hrT]
      exact hstrip i ⟨r, hrT⟩ x
    have hslice : ContDiff ℝ 2 (fun x => (Traj i zs).1 x) := by
      simpa only [Traj] using
        (wholeLineCauchyBUCMildFixedPoint_slice_contDiff_two_positive
          (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
          p hM hT (datum i)
            (wholeLineCauchyGlobalSegmentTime_rate p u₀) zs hs0
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hwindow)
    have hext : wholeLineBUCTrajectoryExtend hT (Traj i) s = Traj i zs :=
      wholeLineBUCTrajectoryExtend_eq hT (Traj i) zs.2
    dsimp only [q, coMovingPath, u]
    rw [hext]
    exact ContDiff.two_shift hslice (c * s)
  have hW : ∀ i : ι, ∀ s ∈ Set.Icc a T,
      Integrable (fun x => weightedPopulation eta (q i) Uw s x ^ 2) ∧
      (∫ x, weightedPopulation eta (q i) Uw s x ^ 2) ≤ F ^ 2 := by
    intro i s hs
    have hbase := (hbudget i.1 i.2).1 s (hsMem s hs)
    constructor
    · exact hbase.1.congr (Eventually.of_forall fun x =>
        (weightedPopulation_sq_eq_weighted_difference
          (eta := eta) (t := s) (x := x) (u := q i) (U := Uw)).symm)
    · calc
        (∫ x, weightedPopulation eta (q i) Uw s x ^ 2) =
            ∫ x, Real.exp (2 * eta * x) * |q i s x - Uw x| ^ 2 := by
              apply integral_congr_ae
              filter_upwards with x
              exact weightedPopulation_sq_eq_weighted_difference
        _ ≤ F ^ 2 := by
          simpa only [q, coMovingPath, u, Traj, datum, M, T] using hbase.2
  have hWx : ∀ i : ι, ∀ s ∈ Set.Icc a T,
      Integrable (fun x => weightedPopulationX eta (q i) Uw s x ^ 2) ∧
      (∫ x, weightedPopulationX eta (q i) Uw s x ^ 2) ≤ G ^ 2 := by
    intro i s hs
    have hbase := (hbudget i.1 i.2).2 s hs
    exact hbase
  obtain ⟨Q, hQ, htrap⟩ :=
    exists_common_shifted_inTimeWaveTrapSet_of_uniform_weighted_H1_family
      hkappa hkappaEta hF hG haT hqC hq0 hqM hq2
        (hreg.U_contDiff_two hTW) hbound.le_exp hW hWx
  refine ⟨N, Q, hQ, ?_⟩
  intro n hn
  let i : ι := ⟨n, hn⟩
  have hi := htrap i
  have hTa : T - a = a := by
    dsimp only [T, a]
    rw [wholeLineCauchyGlobalSegmentTime_eq_two_step]
    ring
  rw [hTa] at hi
  simpa only [q, u, Traj, datum, i, M, T, a, coMovingPath] using hi
