-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedMovingHeatL2Generator_fullGeneratorCandidate_tendsto_sequence
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:38:54.809974+00:00
-- url     : https://prove2.me/submissions/d1273e49-0993-4294-a5a2-56413d501407

import Definitions.hex_d4.hex_7b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorRestartNatural
import Definitions.hex_00.hex_8e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorShiftConvergence
import Mathlib
import Theorems.hex_75.hex_52.Thm_Chemotaxis_Paper1_weightedMovingHeatFullGenerator_local_integrable_bound
import Theorems.hex_e0.hex_10.Thm_Chemotaxis_Paper1_weightedMovingHeatGeneratorKernel_convolution_add
import Theorems.hex_52.hex_2e.Thm_Chemotaxis_Paper1_weightedMovingHeatSlopeErrorSchurData_toCLM_eq

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The generator kernel after a positive time-Hölder gain is locally
integrable.  The only threshold is `0 < theta`. -/
theorem intervalIntegrable_rpow_neg_one_add
    {theta a b : ℝ} (htheta : 0 < theta) :
    IntervalIntegrable (fun r : ℝ => r ^ (-1 + theta)) volume a b := by
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- An `r⁻¹` generator bound combined with a time-Hölder source increment
produces the integrable `r⁻¹⁺ᵗʰᵉᵗᵃ` majorant. -/
theorem generator_holder_remainder_pointwise
    {theta h C H t : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    {A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    (hA : ∀ r ∈ Ioc (0 : ℝ) h, ‖A r‖ ≤ C * r ^ (-(1 : ℝ)))
    (hF : ∀ r ∈ Icc (0 : ℝ) h,
      ‖F (t - r) - F t‖ ≤ H * r ^ theta) :
    ∀ r ∈ Icc (0 : ℝ) h,
      ‖A r (F (t - r) - F t)‖ ≤
        C * H * r ^ (-1 + theta) := by
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    simp only [sub_zero, sub_self, map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hC hH)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _)
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hAnorm : ‖A r‖ ≤ C * r ^ (-(1 : ℝ)) :=
      hA r ⟨hrpos, hr.2⟩
    have hFnorm : ‖F (t - r) - F t‖ ≤ H * r ^ theta := hF r hr
    calc
      ‖A r (F (t - r) - F t)‖ ≤
          ‖A r‖ * ‖F (t - r) - F t‖ :=
        (A r).le_opNorm (F (t - r) - F t)
      _ ≤ (C * r ^ (-(1 : ℝ))) * (H * r ^ theta) := by
        exact mul_le_mul hAnorm hFnorm (norm_nonneg _) (by positivity)
      _ = C * H * (r ^ (-(1 : ℝ)) * r ^ theta) := by ring
      _ = C * H * r ^ (-1 + theta) := by
        rw [← Real.rpow_add hrpos]
/-- Measurability plus the generator and Hölder bounds automatically give
Bochner integrability of the cancellative remainder. -/
theorem intervalIntegrable_generator_holder_remainder
    {theta h C H t : ℝ}
    (htheta : 0 < theta) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    {A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    (hA : ∀ r ∈ Ioc (0 : ℝ) h, ‖A r‖ ≤ C * r ^ (-(1 : ℝ)))
    (hF : ∀ r ∈ Icc (0 : ℝ) h,
      ‖F (t - r) - F t‖ ≤ H * r ^ theta)
    (hmeas : AEStronglyMeasurable
      (fun r => A r (F (t - r) - F t))
      (volume.restrict (uIoc (0 : ℝ) h))) :
    IntervalIntegrable
      (fun r => A r (F (t - r) - F t)) volume 0 h := by
  have hg : IntervalIntegrable
      (fun r : ℝ => C * H * r ^ (-1 + theta)) volume 0 h :=
    (intervalIntegrable_rpow_neg_one_add
      (a := 0) (b := h) htheta).const_mul (C * H)
  refine IntervalIntegrable.mono_fun' hg hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  have hrIcc : r ∈ Icc (0 : ℝ) h := by
    rw [uIoc_of_le hh] at hr
    exact ⟨hr.1.le, hr.2⟩
  exact generator_holder_remainder_pointwise hC hH hA hF r hrIcc
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]
/-- Banach-valued generator orbit FTC on an arbitrary ordered interval. -/
theorem intervalIntegral_generator_orbit_eq_sub_of_le
    {a b : ℝ} (hab : a ≤ b) {orbit orbit' : ℝ → E}
    (hderiv : ∀ r ∈ Icc a b,
      HasDerivAt orbit (orbit' r) r)
    (hint : IntervalIntegrable orbit' volume a b) :
    (∫ r in a..b, orbit' r) = orbit b - orbit a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · simpa [uIcc_of_le hab] using hderiv
  · exact hint
/-- Truncated semigroup-generator cancellation.  This is the endpoint-safe
form: neither generator history is assumed integrable at `r = 0`.  It is the
identity to use before sending the positive cutoff `eps` to zero. -/
theorem intervalIntegral_generator_duhamel_cancellation_truncated
    {eps h t : ℝ} (hepsh : eps ≤ h)
    {S A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    (hfull : IntervalIntegrable
      (fun r => A r (F (t - r))) volume eps h)
    (hconst : IntervalIntegrable
      (fun r => A r (F t)) volume eps h)
    (horbit : ∀ r ∈ Icc eps h,
      HasDerivAt (fun q => S q (F t)) (A r (F t)) r) :
    (∫ r in eps..h, A r (F (t - r))) =
      (∫ r in eps..h, A r (F (t - r) - F t)) +
        (S h (F t) - S eps (F t)) := by
  have hrem : IntervalIntegrable
      (fun r => A r (F (t - r) - F t)) volume eps h := by
    simpa only [map_sub] using hfull.sub hconst
  have hftc : (∫ r in eps..h, A r (F t)) =
      S h (F t) - S eps (F t) := by
    exact intervalIntegral_generator_orbit_eq_sub_of_le
      hepsh horbit hconst
  have hsplit :
      (fun r => A r (F (t - r))) =
        fun r => A r (F (t - r) - F t) + A r (F t) := by
    funext r
    rw [map_sub]
    abel
  rw [hsplit, intervalIntegral.integral_add hrem hconst, hftc]
/-- The truncated generator histories converge to the cancellative endpoint
value.  Unlike the strong corollary below, this theorem never assumes that
`r ↦ A r (F t)` is integrable at zero.

The first limit input is supplied by time-Hölder regularity through
`intervalIntegral_generator_holder_remainder_norm_le`; the second is exactly
strong continuity of the heat semigroup at zero. -/
theorem tendsto_truncated_generator_duhamel_integral
    {h t : ℝ} (hh : 0 ≤ h)
    {eps : ℕ → ℝ}
    (heps_pos : ∀ n, 0 < eps n)
    (hepsh : ∀ n, eps n ≤ h)
    (heps : Tendsto eps atTop (𝓝 0))
    {S A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    (hrem : IntervalIntegrable
      (fun r => A r (F (t - r) - F t)) volume 0 h)
    (hfull : ∀ n, IntervalIntegrable
      (fun r => A r (F (t - r))) volume (eps n) h)
    (hconst : ∀ n, IntervalIntegrable
      (fun r => A r (F t)) volume (eps n) h)
    (horbit : ∀ n, ∀ r ∈ Icc (eps n) h,
      HasDerivAt (fun q => S q (F t)) (A r (F t)) r)
    (hSzero : Tendsto (fun n => S (eps n) (F t)) atTop (𝓝 (F t))) :
    Tendsto
      (fun n => ∫ r in eps n..h, A r (F (t - r)))
      atTop
      (𝓝 ((∫ r in (0 : ℝ)..h, A r (F (t - r) - F t)) +
        (S h - 1) (F t))) := by
  let R : ℝ → E := fun r => A r (F (t - r) - F t)
  let P : ℝ → E := fun e => ∫ r in (0 : ℝ)..e, R r
  have heps_mem : ∀ n, eps n ∈ uIcc (0 : ℝ) h := by
    intro n
    rw [uIcc_of_le hh]
    exact ⟨(heps_pos n).le, hepsh n⟩
  have hPcont : ContinuousOn P (uIcc (0 : ℝ) h) := by
    exact intervalIntegral.continuousOn_primitive_interval'
      (by simpa only [R] using hrem) left_mem_uIcc
  have hepsWithin : Tendsto eps atTop (𝓝[uIcc (0 : ℝ) h] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨heps, Eventually.of_forall heps_mem⟩
  have hPzero : P 0 = 0 := by simp [P]
  have hPtendsto : Tendsto (fun n => P (eps n)) atTop (𝓝 0) := by
    have hcomp := Filter.Tendsto.comp
      (hPcont 0 left_mem_uIcc) hepsWithin
    have hsimpa := hcomp
    simp only [hPzero] at hsimpa ⊢; exact hsimpa
  have hremTrunc : Tendsto
      (fun n => ∫ r in eps n..h, R r) atTop
      (𝓝 (∫ r in (0 : ℝ)..h, R r)) := by
    have hconstRem : Tendsto
        (fun _ : ℕ => ∫ r in (0 : ℝ)..h, R r) atTop
        (𝓝 (∫ r in (0 : ℝ)..h, R r)) := tendsto_const_nhds
    have ht := hconstRem.sub hPtendsto
    have ht' : Tendsto
        (fun n => (∫ r in (0 : ℝ)..h, R r) - P (eps n)) atTop
        (𝓝 (∫ r in (0 : ℝ)..h, R r)) := by
      simpa using ht
    refine Filter.Tendsto.congr' ?_ ht'
    filter_upwards with n
    have h0e : IntervalIntegrable R volume 0 (eps n) :=
      hrem.mono_set
        (uIcc_subset_uIcc left_mem_uIcc (heps_mem n))
    have heh : IntervalIntegrable R volume (eps n) h :=
      hrem.mono_set
        (uIcc_subset_uIcc (heps_mem n) right_mem_uIcc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0e heh
    have heq : (∫ r in eps n..h, R r) =
        (∫ r in (0 : ℝ)..h, R r) - ∫ r in (0 : ℝ)..eps n, R r := by
      rw [← hadd]
      abel
    simpa only [P] using heq.symm
  have horbitTrunc : Tendsto
      (fun n => S h (F t) - S (eps n) (F t)) atTop
      (𝓝 (S h (F t) - F t)) :=
    tendsto_const_nhds.sub hSzero
  have hsum := hremTrunc.add horbitTrunc
  apply hsum.congr'
  filter_upwards with n
  have hc := intervalIntegral_generator_duhamel_cancellation_truncated
    (hepsh n) (hfull n) (hconst n) (horbit n)
  rw [hc]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
noncomputable section
namespace Chemotaxis.Paper1
/-- Operator-norm bound for the concrete positive-time realization. -/
theorem weightedMovingHeatL2CLM_norm_le
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatL2CLM eta c t ht‖ ≤
      weightedMovingHeatGrowth eta c t := by
  exact LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _)
    (weightedMovingHeatL2Fun_norm_le ht)
theorem weightedMovingHeatL2Semigroup_of_pos
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatL2Semigroup eta c t =
      weightedMovingHeatL2CLM eta c t ht := by
  simp only [weightedMovingHeatL2Semigroup, dif_pos ht]
theorem weightedMovingHeatL2Semigroup_norm_le_of_pos
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatL2Semigroup eta c t‖ ≤
      weightedMovingHeatGrowth eta c t := by
  rw [weightedMovingHeatL2Semigroup_of_pos ht]
  exact weightedMovingHeatL2CLM_norm_le ht
/-- At positive time the weighted moving flow is the ordinary BUC heat flow,
evaluated at the drifted point and multiplied by the conjugation growth. -/
theorem weightedMovingHeatEta_eq_growth_heatBUCTotal_shift
    {eta c t : ℝ} (ht : 0 < t) (g : WholeLineBUC) (x : ℝ) :
    weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x =
      weightedMovingHeatGrowth eta c t *
        (wholeLineHeatBUCTotal t g).1
          (x + (c - 2 * eta) * t) := by
  simp only [wholeLineHeatBUCTotal, dif_pos ht, wholeLineHeatBUC_apply]
  unfold weightedMovingHeatEta weightedMovingHeatMarkovKernel heatSemigroup
  rfl
/-- Uniform pointwise control of the weighted moving heat error on a
Lipschitz BUC datum. -/
theorem weightedMovingHeatEta_sub_le_bucErrorBound
    {eta c t : ℝ} (ht : 0 < t) {C : NNReal} {g : WholeLineBUC}
    (hg : LipschitzWith C (g.1 : ℝ → ℝ)) (x : ℝ) :
    |weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x - g.1 x| ≤
      weightedMovingHeatBUCErrorBound eta c C g t := by
  let d : ℝ := c - 2 * eta
  let H : WholeLineBUC := wholeLineHeatBUCTotal t g
  let a : ℝ := weightedMovingHeatGrowth eta c t
  have ha : 0 ≤ a := by
    dsimp [a, weightedMovingHeatGrowth]
    positivity
  have hheat : |H.1 (x + d * t) - g.1 (x + d * t)| ≤ dist H g := by
    calc
      |H.1 (x + d * t) - g.1 (x + d * t)| =
          |(H - g).1 (x + d * t)| := rfl
      _ ≤ ‖H - g‖ := WholeLineBUC.abs_apply_le_norm (H - g) _
      _ = dist H g := (WholeLineBUC.dist_eq_norm_sub H g).symm
  have hshift : |g.1 (x + d * t) - g.1 x| ≤ (C : ℝ) * |d * t| := by
    simpa [Real.dist_eq] using hg.dist_le_mul (x + d * t) x
  have hgx : |g.1 x| ≤ ‖g‖ := WholeLineBUC.abs_apply_le_norm g x
  rw [weightedMovingHeatEta_eq_growth_heatBUCTotal_shift ht]
  change |a * H.1 (x + d * t) - g.1 x| ≤ _
  have hdecomp :
      a * H.1 (x + d * t) - g.1 x =
        a * (H.1 (x + d * t) - g.1 (x + d * t)) +
          a * (g.1 (x + d * t) - g.1 x) +
            (a - 1) * g.1 x := by ring
  rw [hdecomp]
  calc
    |a * (H.1 (x + d * t) - g.1 (x + d * t)) +
          a * (g.1 (x + d * t) - g.1 x) + (a - 1) * g.1 x| ≤
        |a * (H.1 (x + d * t) - g.1 (x + d * t))| +
          |a * (g.1 (x + d * t) - g.1 x)| +
            |(a - 1) * g.1 x| := by
      calc
        _ ≤ |a * (H.1 (x + d * t) - g.1 (x + d * t)) +
              a * (g.1 (x + d * t) - g.1 x)| +
              |(a - 1) * g.1 x| := abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ = a * |H.1 (x + d * t) - g.1 (x + d * t)| +
          a * |g.1 (x + d * t) - g.1 x| + |a - 1| * |g.1 x| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha]
    _ ≤ a * dist H g + a * ((C : ℝ) * |d * t|) +
          |a - 1| * ‖g‖ := by
      gcongr
    _ = weightedMovingHeatBUCErrorBound eta c C g t := by
      dsimp [weightedMovingHeatBUCErrorBound, a, H, d]
      ring
/-- The preceding uniform error majorant tends to zero at time zero. -/
theorem weightedMovingHeatBUCErrorBound_tendsto_zero
    (eta c : ℝ) (C : NNReal) (g : WholeLineBUC) :
    Tendsto (weightedMovingHeatBUCErrorBound eta c C g) (𝓝 0) (𝓝 0) := by
  have hgrowth : ContinuousAt (weightedMovingHeatGrowth eta c) 0 := by
    unfold weightedMovingHeatGrowth
    fun_prop
  have hheat : ContinuousAt
      (fun t : ℝ => dist (wholeLineHeatBUCTotal t g) g) 0 :=
    (wholeLineHeatBUCTotal_continuousAt_zero g).dist continuousAt_const
  have hshift : ContinuousAt
      (fun t : ℝ => (C : ℝ) * |(c - 2 * eta) * t|) 0 := by
    fun_prop
  have habsGrowth : ContinuousAt
      (fun t : ℝ => |weightedMovingHeatGrowth eta c t - 1|) 0 := by
    fun_prop
  have hcont : ContinuousAt
      (weightedMovingHeatBUCErrorBound eta c C g) 0 :=
    (hgrowth.mul (hheat.add hshift)).add
      (habsGrowth.mul continuousAt_const)
  convert hcont.tendsto using 1
  simp [weightedMovingHeatBUCErrorBound, weightedMovingHeatGrowth]
/-- The concrete weighted heat integral only depends on the a.e. class of
its datum. -/
theorem weightedMovingHeatEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatEta eta c t f x =
      weightedMovingHeatEta eta c t g x := by
  unfold weightedMovingHeatEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
/-- Pairing control for an `L²` class represented by an integrable Lipschitz
BUC function.  This is the compact-core estimate used in the density
argument for strong continuity. -/
theorem weightedMovingHeatL2Semigroup_inner_error_le_of_bucRep
    {eta c t : ℝ} (ht : 0 < t) {C : NNReal}
    (Z : WholeLineRealL2) (g : WholeLineBUC)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] (g.1 : ℝ → ℝ))
    (hg : LipschitzWith C (g.1 : ℝ → ℝ))
    (hg_int : Integrable (g.1 : ℝ → ℝ)) :
    |⟪weightedMovingHeatL2Semigroup eta c t Z, Z⟫ - ‖Z‖ ^ 2| ≤
      weightedMovingHeatBUCErrorBound eta c C g t *
        ∫ x : ℝ, |g.1 x| := by
  let S : WholeLineRealL2 := weightedMovingHeatL2Semigroup eta c t Z
  let E : ℝ := weightedMovingHeatBUCErrorBound eta c C g t
  have hSrep : (S : ℝ → ℝ) =ᵐ[volume]
      weightedMovingHeatEta eta c t (Z : ℝ → ℝ) := by
    dsimp [S]
    rw [weightedMovingHeatL2Semigroup_of_pos ht]
    exact weightedMovingHeatL2Fun_coe_ae ht Z
  have hprod : Integrable (fun x : ℝ =>
      g.1 x * weightedMovingHeatEta eta c t (Z : ℝ → ℝ) x) := by
    have hmul := (Lp.memLp Z).integrable_mul (Lp.memLp S)
    exact hmul.congr (hrep.mul hSrep)
  have hself : Integrable (fun x : ℝ => g.1 x * g.1 x) := by
    have hmul := (Lp.memLp Z).integrable_mul (Lp.memLp Z)
    exact hmul.congr (hrep.mul hrep)
  have hZS := wholeLineIntegral_mul_eq_inner_of_aeEq Z S hrep hSrep
  have hZZ := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  have heq :
      ⟪S, Z⟫ - ‖Z‖ ^ 2 =
        ∫ x : ℝ, g.1 x *
          (weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x - g.1 x) := by
    rw [real_inner_comm, ← hZS, ← real_inner_self_eq_norm_sq, ← hZZ,
      ← integral_sub hprod hself]
    apply integral_congr_ae
    filter_upwards with x
    rw [weightedMovingHeatEta_congr_ae hrep x]
    ring
  rw [show weightedMovingHeatL2Semigroup eta c t Z = S from rfl, heq]
  calc
    |∫ x : ℝ, g.1 x *
          (weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x - g.1 x)| ≤
        ∫ x : ℝ, E * |g.1 x| := by
      change ‖∫ x : ℝ, g.1 x *
          (weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x - g.1 x)‖ ≤ _
      apply norm_integral_le_of_norm_le (hg_int.abs.const_mul E)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      simpa [E, mul_comm] using mul_le_mul_of_nonneg_left
        (weightedMovingHeatEta_sub_le_bucErrorBound ht hg x)
        (abs_nonneg (g.1 x))
    _ = E * ∫ x : ℝ, |g.1 x| := by rw [integral_const_mul]
    _ = weightedMovingHeatBUCErrorBound eta c C g t *
        ∫ x : ℝ, |g.1 x| := rfl
/-- Squared `L²` error bound on the Lipschitz BUC core. -/
theorem weightedMovingHeatL2Semigroup_norm_sub_sq_le_of_bucRep
    {eta c t : ℝ} (ht : 0 < t) {C : NNReal}
    (Z : WholeLineRealL2) (g : WholeLineBUC)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] (g.1 : ℝ → ℝ))
    (hg : LipschitzWith C (g.1 : ℝ → ℝ))
    (hg_int : Integrable (g.1 : ℝ → ℝ)) :
    ‖weightedMovingHeatL2Semigroup eta c t Z - Z‖ ^ 2 ≤
      (weightedMovingHeatGrowth eta c t ^ 2 - 1) * ‖Z‖ ^ 2 +
        2 * weightedMovingHeatBUCErrorBound eta c C g t *
          ∫ x : ℝ, |g.1 x| := by
  let S : WholeLineRealL2 := weightedMovingHeatL2Semigroup eta c t Z
  let a : ℝ := weightedMovingHeatGrowth eta c t
  let E : ℝ := weightedMovingHeatBUCErrorBound eta c C g t
  let I : ℝ := ∫ x : ℝ, |g.1 x|
  have ha : 0 ≤ a := by
    dsimp [a, weightedMovingHeatGrowth]
    positivity
  have hSnorm : ‖S‖ ≤ a * ‖Z‖ := by
    calc
      ‖S‖ ≤ ‖weightedMovingHeatL2Semigroup eta c t‖ * ‖Z‖ :=
        (weightedMovingHeatL2Semigroup eta c t).le_opNorm Z
      _ ≤ a * ‖Z‖ := mul_le_mul_of_nonneg_right
        (weightedMovingHeatL2Semigroup_norm_le_of_pos ht) (norm_nonneg _)
  have hSsq : ‖S‖ ^ 2 ≤ (a * ‖Z‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).2 hSnorm
  have hpairAbs : |⟪S, Z⟫ - ‖Z‖ ^ 2| ≤ E * I := by
    simpa [S, E, I] using
      weightedMovingHeatL2Semigroup_inner_error_le_of_bucRep
        ht Z g hrep hg hg_int
  have hpair : ‖Z‖ ^ 2 - E * I ≤ ⟪S, Z⟫ := by
    have := neg_le_of_abs_le hpairAbs
    linarith
  change ‖S - Z‖ ^ 2 ≤ (a ^ 2 - 1) * ‖Z‖ ^ 2 + 2 * E * I
  rw [norm_sub_sq_real]
  nlinarith
/-- Strong continuity at zero on the integrable Lipschitz BUC core. -/
theorem weightedMovingHeatL2Semigroup_tendsto_zero_of_bucRep
    {eta c : ℝ} {C : NNReal}
    (Z : WholeLineRealL2) (g : WholeLineBUC)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] (g.1 : ℝ → ℝ))
    (hg : LipschitzWith C (g.1 : ℝ → ℝ))
    (hg_int : Integrable (g.1 : ℝ → ℝ)) :
    Tendsto (fun t : ℝ => weightedMovingHeatL2Semigroup eta c t Z)
      (nhdsWithin 0 (Ioi 0)) (nhds Z) := by
  let I : ℝ := ∫ x : ℝ, |g.1 x|
  let R : ℝ → ℝ := fun t =>
    (weightedMovingHeatGrowth eta c t ^ 2 - 1) * ‖Z‖ ^ 2 +
      2 * weightedMovingHeatBUCErrorBound eta c C g t * I
  have hgrowth : Tendsto (weightedMovingHeatGrowth eta c)
      (nhds 0) (nhds 1) := by
    have hcont : ContinuousAt (weightedMovingHeatGrowth eta c) 0 := by
      unfold weightedMovingHeatGrowth
      fun_prop
    simpa [weightedMovingHeatGrowth] using hcont.tendsto
  have hE := weightedMovingHeatBUCErrorBound_tendsto_zero eta c C g
  have hRfull : Tendsto R (nhds 0) (nhds 0) := by
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (nhds 0) (nhds 1) :=
      tendsto_const_nhds
    have hfirst := ((hgrowth.pow 2).sub hone).mul_const (‖Z‖ ^ 2)
    have hsecond := (hE.const_mul 2).mul_const I
    simpa [R] using hfirst.add hsecond
  have hR : Tendsto R (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    hRfull.mono_left inf_le_left
  have hsq : Tendsto
      (fun t : ℝ =>
        ‖weightedMovingHeatL2Semigroup eta c t Z - Z‖ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact weightedMovingHeatL2Semigroup_norm_sub_sq_le_of_bucRep
        ht Z g hrep hg hg_int
    · exact hR
  have hnorm : Tendsto
      (fun t : ℝ => ‖weightedMovingHeatL2Semigroup eta c t Z - Z‖)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hsqrt := hsq.sqrt
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg] using hsqrt
  apply tendsto_iff_dist_tendsto_zero.2
  simpa [dist_eq_norm] using hnorm
/-- Strong continuity at zero for an `L²` class with a smooth
compactly-supported representative. -/
theorem weightedMovingHeatL2Semigroup_tendsto_zero_of_smoothCompactRep
    {eta c : ℝ} (Z : WholeLineRealL2) {g : ℝ → ℝ}
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] g)
    (hcompact : HasCompactSupport g) (hsmooth : ContDiff ℝ ∞ g) :
    Tendsto (fun t : ℝ => weightedMovingHeatL2Semigroup eta c t Z)
      (nhdsWithin 0 (Ioi 0)) (nhds Z) := by
  obtain ⟨C, hC⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hcompact hsmooth (by simp)
  obtain ⟨M, hM⟩ :=
    hsmooth.continuous.bounded_above_of_compact_support hcompact
  let gBUC : WholeLineBUC := wholeLineBUCOfUniformBound g
    hC.uniformContinuous M (fun x => by
      simpa [Real.norm_eq_abs] using hM x)
  have hrepBUC : (Z : ℝ → ℝ) =ᵐ[volume] (gBUC.1 : ℝ → ℝ) := by
    exact hrep
  have hgBUC : LipschitzWith C (gBUC.1 : ℝ → ℝ) := by
    exact hC
  have hgInt : Integrable (gBUC.1 : ℝ → ℝ) := by
    exact hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  exact weightedMovingHeatL2Semigroup_tendsto_zero_of_bucRep
    Z gBUC hrepBUC hgBUC hgInt
/-- Strong continuity at time zero on all of whole-line `L²`.  The proof
extends the smooth compact-support core result using the locally uniform
operator bound. -/
theorem weightedMovingHeatL2Semigroup_tendsto_zero
    (eta c : ℝ) (Z : WholeLineRealL2) :
    Tendsto (fun t : ℝ => weightedMovingHeatL2Semigroup eta c t Z)
      (nhdsWithin 0 (Ioi 0)) (nhds Z) := by
  let M : ℝ := Real.exp |eta ^ 2 - c * eta|
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hgrowth_le : ∀ {t : ℝ}, 0 < t → t < 1 →
      weightedMovingHeatGrowth eta c t ≤ M := by
    intro t ht ht1
    unfold weightedMovingHeatGrowth
    dsimp [M]
    apply Real.exp_le_exp.mpr
    calc
      (eta ^ 2 - c * eta) * t ≤ |(eta ^ 2 - c * eta) * t| :=
        le_abs_self _
      _ = |eta ^ 2 - c * eta| * t := by rw [abs_mul, abs_of_pos ht]
      _ ≤ |eta ^ 2 - c * eta| * 1 :=
        mul_le_mul_of_nonneg_left ht1.le (abs_nonneg _)
      _ = |eta ^ 2 - c * eta| := mul_one _
  rw [Metric.tendsto_nhds]
  intro eps heps
  let delta : ℝ := eps / (4 * (M + 1))
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (F := ℝ) (E := ℝ) (μ := (volume : Measure ℝ)) (p := 2)
    (by norm_num)
  obtain ⟨G, hGmem, hZG⟩ := hdense.exists_dist_lt Z hdelta
  rcases hGmem with ⟨g, hGrep, hgCompact, hgSmooth⟩
  have hGtend :=
    weightedMovingHeatL2Semigroup_tendsto_zero_of_smoothCompactRep
      (eta := eta) (c := c) G hGrep hgCompact hgSmooth
  have hGevent : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      dist (weightedMovingHeatL2Semigroup eta c t G) G < eps / 2 :=
    (Metric.tendsto_nhds.1 hGtend) (eps / 2) (half_pos heps)
  have htlt : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), t < (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, htlt, hGevent] with t ht ht1 hcore
  have hop : ‖weightedMovingHeatL2Semigroup eta c t‖ ≤ M :=
    (weightedMovingHeatL2Semigroup_norm_le_of_pos ht).trans
      (hgrowth_le ht ht1)
  have hmap : dist
      (weightedMovingHeatL2Semigroup eta c t Z)
      (weightedMovingHeatL2Semigroup eta c t G) ≤ M * dist Z G := by
    exact ((weightedMovingHeatL2Semigroup eta c t).dist_le_opNorm Z G).trans
      (mul_le_mul_of_nonneg_right hop dist_nonneg)
  have hdeltaEq : (M + 1) * delta = eps / 4 := by
    dsimp [delta]
    field_simp
  have htail : M * dist Z G + dist G Z < eps / 4 := by
    rw [dist_comm G Z]
    calc
      M * dist Z G + dist Z G = (M + 1) * dist Z G := by ring
      _ < (M + 1) * delta :=
        mul_lt_mul_of_pos_left hZG (add_pos_of_pos_of_nonneg hM zero_le_one)
      _ = eps / 4 := hdeltaEq
  calc
    dist (weightedMovingHeatL2Semigroup eta c t Z) Z ≤
        dist (weightedMovingHeatL2Semigroup eta c t Z)
            (weightedMovingHeatL2Semigroup eta c t G) +
          dist (weightedMovingHeatL2Semigroup eta c t G) G + dist G Z := by
      calc
        _ ≤ dist (weightedMovingHeatL2Semigroup eta c t Z)
              (weightedMovingHeatL2Semigroup eta c t G) +
            dist (weightedMovingHeatL2Semigroup eta c t G) Z :=
          dist_triangle _ _ _
        _ ≤ dist (weightedMovingHeatL2Semigroup eta c t Z)
              (weightedMovingHeatL2Semigroup eta c t G) +
            (dist (weightedMovingHeatL2Semigroup eta c t G) G +
              dist G Z) := add_le_add le_rfl (dist_triangle _ _ _)
        _ = _ := by ring
    _ ≤ M * dist Z G +
        dist (weightedMovingHeatL2Semigroup eta c t G) G + dist G Z := by
      gcongr
    _ < eps := by linarith
theorem WholeLineL2SchurKernelData.toCLM_norm_le
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) : ‖hK.toCLM‖ ≤ C := by
  exact LinearMap.mkContinuous_norm_le _ hK.mass_nonneg hK.toL2Fun_norm_le
theorem weightedMovingHeatGeneratorMass_le_bound
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatGeneratorMass eta c t ≤
      weightedMovingHeatGeneratorMassBound eta c t := by
  let H2 : ℝ → ℝ := fun z =>
    |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z|
  let H1 : ℝ → ℝ := fun z =>
    |deriv (fun w : ℝ => heatKernel t w) z|
  let H0 : ℝ → ℝ := fun z => heatKernel t z
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGrowth eta c t *
      (H2 z + |c - 2 * eta| * H1 z +
        |eta ^ 2 - c * eta| * H0 z)
  have hGint : Integrable G volume := by
    have h2 :=
      Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
    have h1 := heatKernel_deriv_abs_integrable ht
    have h0 := heatKernel_integrable ht
    dsimp only [G, H2, H1, H0]
    exact ((h2.add (h1.const_mul |c - 2 * eta|)).add
      (h0.const_mul |eta ^ 2 - c * eta|)).const_mul
        (weightedMovingHeatGrowth eta c t)
  have hbaseInt := weightedMovingHeatGeneratorBase_abs_integrable
    (eta := eta) (c := c) ht
  have hpoint : ∀ z,
      |weightedMovingHeatGeneratorBase eta c t z| ≤ G z := by
    intro z
    have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
    have hk : 0 ≤ heatKernel t z := heatKernel_nonneg ht z
    unfold weightedMovingHeatGeneratorBase
    rw [abs_mul, abs_of_nonneg hg]
    dsimp only [G, H2, H1, H0]
    apply mul_le_mul_of_nonneg_left _ hg
    calc
      |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z +
          (c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z +
          (eta ^ 2 - c * eta) * heatKernel t z| ≤
          |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |(c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z| +
            |(eta ^ 2 - c * eta) * heatKernel t z| := by
        exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |c - 2 * eta| * |deriv (fun w : ℝ => heatKernel t w) z| +
            |eta ^ 2 - c * eta| * heatKernel t z := by
        rw [abs_mul, abs_mul, abs_of_nonneg hk]
  have hmono : weightedMovingHeatGeneratorMass eta c t ≤ ∫ z : ℝ, G z := by
    unfold weightedMovingHeatGeneratorMass
    exact integral_mono hbaseInt hGint hpoint
  have h2int : Integrable H2 volume :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
  have h1int : Integrable H1 volume := heatKernel_deriv_abs_integrable ht
  have h0int : Integrable H0 volume := heatKernel_integrable ht
  have hG_eval :
      (∫ z : ℝ, G z) = weightedMovingHeatGrowth eta c t *
        ((∫ z : ℝ, H2 z) +
          |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi * t)) +
          |eta ^ 2 - c * eta|) := by
    have hadd12 :
        (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) =
          (∫ z : ℝ, H2 z) +
            ∫ z : ℝ, |c - 2 * eta| * H1 z :=
      integral_add h2int (h1int.const_mul |c - 2 * eta|)
    have hadd120 :
        (∫ z : ℝ,
            (H2 z + |c - 2 * eta| * H1 z) +
              |eta ^ 2 - c * eta| * H0 z) =
          (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) +
            ∫ z : ℝ, |eta ^ 2 - c * eta| * H0 z :=
      integral_add (h2int.add (h1int.const_mul |c - 2 * eta|))
        (h0int.const_mul |eta ^ 2 - c * eta|)
    dsimp only [G]
    rw [integral_const_mul]
    rw [hadd120, hadd12]
    rw [integral_const_mul, integral_const_mul,
      heatKernel_deriv_abs_integral ht,
      heatKernel_integral_eq_one ht, mul_one]
  rw [hG_eval] at hmono
  unfold weightedMovingHeatGeneratorMassBound
  refine hmono.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have h2bound :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integral_le ht
  linarith
theorem weightedMovingHeatGeneratorL2CLM_norm_le
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatGeneratorL2CLM eta c t ht‖ ≤
      weightedMovingHeatGeneratorMass eta c t :=
  (weightedMovingHeatGeneratorSchurData eta c t ht).toCLM_norm_le
/-- On `(0,h]`, the inverse square-root singularity is dominated by the
inverse-time singularity with coefficient `sqrt h`. -/
theorem rpow_neg_half_le_sqrt_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    r ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt h * r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hsqrt : Real.sqrt r ≤ Real.sqrt h := Real.sqrt_le_sqrt hrh
  have hinv0 : 0 ≤ r ^ (-(1 : ℝ)) := Real.rpow_nonneg hr0 _
  have hfactor :
      r ^ (-(1 / 2 : ℝ)) =
        Real.sqrt r * r ^ (-(1 : ℝ)) := by
    calc
      r ^ (-(1 / 2 : ℝ)) =
          r ^ ((1 / 2 : ℝ) + (-(1 : ℝ))) := by congr 1; ring
      _ = r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ)) := by
        rw [Real.rpow_add hr]
      _ = Real.sqrt r * r ^ (-(1 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hsqrt hinv0
/-- On `(0,h]`, a constant is dominated by `h / r`. -/
theorem one_le_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    1 ≤ h * r ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg_one]
  exact (le_div_iff₀ hr).2 (by simpa using hrh)
theorem weightedMovingHeatGeneratorHorizonConst_nonneg
    {eta c h : ℝ} (hh : 0 ≤ h) :
    0 ≤ weightedMovingHeatGeneratorHorizonConst eta c h := by
  unfold weightedMovingHeatGeneratorHorizonConst
  positivity
/-- The explicit generator mass majorant has the native analytic-semigroup
`r⁻¹` bound on every finite window `(0,h]`. -/
theorem weightedMovingHeatGeneratorMassBound_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    weightedMovingHeatGeneratorMassBound eta c r ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hlambda :
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * h := by
    calc
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * r :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hr0
      _ ≤ |eta ^ 2 - c * eta| * h :=
        mul_le_mul_of_nonneg_left hrh (abs_nonneg _)
  have hgrowth :
      weightedMovingHeatGrowth eta c r ≤
        Real.exp (|eta ^ 2 - c * eta| * h) := by
    unfold weightedMovingHeatGrowth
    exact Real.exp_le_exp.mpr hlambda
  have hhalf := rpow_neg_half_le_sqrt_mul_rpow_neg_one hr hrh
  have hone := one_le_mul_rpow_neg_one hr hrh
  have hgradCoeff :
      0 ≤ |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) := by
    positivity
  have hzeroCoeff : 0 ≤ |eta ^ 2 - c * eta| := abs_nonneg _
  have hgrad := mul_le_mul_of_nonneg_left hhalf hgradCoeff
  have hgrad' :
      |c - 2 * eta| *
          ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) ≤
        (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
          (Real.sqrt h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_assoc] using hgrad
  have hzero := mul_le_mul_of_nonneg_left hone hzeroCoeff
  have hzero' :
      |eta ^ 2 - c * eta| ≤
        |eta ^ 2 - c * eta| * (h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_one] using hzero
  have hbracket :
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| ≤
        ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by
    calc
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta| ≤
          (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
              (Real.sqrt h * r ^ (-(1 : ℝ))) +
            |eta ^ 2 - c * eta| *
              (h * r ^ (-(1 : ℝ))) := by
        exact add_le_add (add_le_add le_rfl hgrad') hzero'
      _ = ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by ring
  have hraw0 :
      0 ≤ (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| := by
    positivity
  unfold weightedMovingHeatGeneratorMassBound
  rw [two_div_sqrt_four_pi_mul_eq_rpow_cauchy hr]
  calc
    weightedMovingHeatGrowth eta c r *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) ≤
        Real.exp (|eta ^ 2 - c * eta| * h) *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) :=
      mul_le_mul_of_nonneg_right hgrowth hraw0
    _ ≤ Real.exp (|eta ^ 2 - c * eta| * h) *
          (((5 * Real.sqrt 2 / 2) +
              |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
              |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hbracket (Real.exp_nonneg _)
    _ = weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
      unfold weightedMovingHeatGeneratorHorizonConst
      ring
/-- Native `r⁻¹` operator-norm input for the abstract generator-cancellation
lemma, now discharged by the concrete conjugated Gaussian kernel. -/
theorem weightedMovingHeatGeneratorL2CLM_norm_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    ‖weightedMovingHeatGeneratorL2CLM eta c r hr‖ ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  exact (weightedMovingHeatGeneratorL2CLM_norm_le hr).trans
    ((weightedMovingHeatGeneratorMass_le_bound hr).trans
      (weightedMovingHeatGeneratorMassBound_le_horizon hr hrh))
/-- The concrete representative of the generator-smoothed `L²` class is the
signed Gaussian generator convolution. -/
theorem weightedMovingHeatGeneratorL2CLM_coe_ae
    {eta c r : ℝ} (hr : 0 < r) (Z : WholeLineRealL2) :
    (((weightedMovingHeatGeneratorL2CLM eta c r hr) Z :
        WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ y : ℝ,
        weightedMovingHeatGeneratorKernel eta c r x y * Z y := by
  exact (weightedMovingHeatGeneratorSchurData eta c r hr).toL2Fun_coe_ae Z
theorem weightedMovingHeatL2Generator_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Generator eta c r =
      weightedMovingHeatGeneratorL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Generator, dif_pos hr]
/-- Directly packaged `hA` input for
`generator_holder_remainder_pointwise` and its integral corollaries. -/
theorem weightedMovingHeatL2Generator_norm_le_horizon
    (eta c h : ℝ) :
    ∀ r ∈ Ioc (0 : ℝ) h,
      ‖weightedMovingHeatL2Generator eta c r‖ ≤
        weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
  intro r hr
  rw [weightedMovingHeatL2Generator_of_pos hr.1]
  exact weightedMovingHeatGeneratorL2CLM_norm_le_horizon hr.1 hr.2
/-- Absolute integrability of the generator/heat double kernel against an
arbitrary `L²` datum. -/
theorem weightedMovingHeatGeneratorKernel_comp_integrable
    {eta c r q x : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) :
    Integrable
      (fun p : ℝ × ℝ =>
        weightedMovingHeatGeneratorKernel eta c r x p.1 *
          weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2)
      (volume.prod volume) := by
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGeneratorKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  let K : ℝ :=
    (∫ z : ℝ,
        weightedMovingHeatMarkovKernel eta c q (0 : ℝ) z ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) *
      (∫ z : ℝ, Z z ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  have hJmeas : AEStronglyMeasurable J (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    dsimp [J]
    exact (((weightedMovingHeatGeneratorKernel_measurable
      (eta := eta) (c := c) hr).comp
        (measurable_const.prodMk measurable_fst)).mul
      ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_fst.prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)
  have hsections : ∀ y : ℝ, Integrable (fun z : ℝ => J (y, z)) := by
    intro y
    have hraw := (weightedMovingHeatMarkovKernel_mul_integrable
      (eta := eta) (c := c) hq y Z).const_mul
        (weightedMovingHeatGeneratorKernel eta c r x y)
    simpa [J, mul_assoc] using hraw
  have hrowSq : ∀ y : ℝ,
      (∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c q y z ^ (2 : ℝ)) =
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c q (0 : ℝ) z ^ (2 : ℝ) := by
    intro y
    unfold weightedMovingHeatMarkovKernel
    have hshift (a : ℝ) :
        (∫ z : ℝ, heatKernel q (a - z) ^ (2 : ℝ)) =
          ∫ z : ℝ, heatKernel q z ^ (2 : ℝ) := by
      calc
        (∫ z : ℝ, heatKernel q (a - z) ^ (2 : ℝ)) =
            ∫ z : ℝ, (fun w : ℝ => heatKernel q w ^ (2 : ℝ))
              (z + (-a)) := by
                apply integral_congr_ae
                filter_upwards with z
                rw [← heatKernel_neg]
                congr 3
                ring
        _ = ∫ z : ℝ, heatKernel q z ^ (2 : ℝ) :=
          MeasureTheory.integral_add_right_eq_self
            (μ := (volume : Measure ℝ))
            (fun w : ℝ => heatKernel q w ^ (2 : ℝ)) (-a)
    rw [hshift (y + (c - 2 * eta) * q)]
    simpa only [zero_add] using (hshift ((c - 2 * eta) * q)).symm
  have hholder : ∀ y : ℝ,
      ∫ z : ℝ, ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ ≤ K := by
    intro y
    have hheat : MemLp (weightedMovingHeatMarkovKernel eta c q y)
        (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using weightedMovingHeatMarkovKernel_memLp_two
        (eta := eta) (c := c) hq y
    have hZ : MemLp (Z : ℝ → ℝ) (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using Lp.memLp Z
    have hraw := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := volume)
      (f := weightedMovingHeatMarkovKernel eta c q y) (g := (Z : ℝ → ℝ))
      Real.HolderConjugate.two_two hheat hZ
    calc
      ∫ z : ℝ, ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ ≤
          (∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) *
            (∫ z : ℝ, Z z ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hraw
      _ = K := by rw [hrowSq y]
  have hsecMeas : AEStronglyMeasurable
      (fun y : ℝ => ∫ z : ℝ, ‖J (y, z)‖) volume :=
    hJmeas.norm.integral_prod_right'
  have hmajorInt : Integrable
      (fun y : ℝ => K *
        |weightedMovingHeatGeneratorKernel eta c r x y|) volume :=
    (weightedMovingHeatGeneratorKernel_abs_row_integrable
      (eta := eta) (c := c) hr x).const_mul K
  have hsecBound : ∀ y : ℝ,
      (∫ z : ℝ, ‖J (y, z)‖) ≤
        K * |weightedMovingHeatGeneratorKernel eta c r x y| := by
    intro y
    rw [show (∫ z : ℝ, ‖J (y, z)‖) =
        |weightedMovingHeatGeneratorKernel eta c r x y| *
          ∫ z : ℝ,
            ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      simp only [abs_mul]
      ring]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hholder y) (abs_nonneg _)
  exact (integrable_prod_iff hJmeas).2
    ⟨Eventually.of_forall hsections,
      hmajorInt.mono' hsecMeas (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hsecBound y)⟩
/-- The positive-time generator commutes through a later heat step.  This is
the concrete `L²` version of `A(r) S(q) = A(r+q)`. -/
theorem weightedMovingHeatGeneratorL2CLM_comp_heat
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (weightedMovingHeatGeneratorL2CLM eta c r hr).comp
        (weightedMovingHeatL2CLM eta c q hq) =
      weightedMovingHeatGeneratorL2CLM eta c (r + q) (add_pos hr hq) := by
  ext Z
  simp only [ContinuousLinearMap.comp_apply, weightedMovingHeatL2CLM_apply]
  have houter := weightedMovingHeatGeneratorL2CLM_coe_ae
    (eta := eta) (c := c) hr (weightedMovingHeatL2Fun eta c q hq Z)
  have hinner := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) hq Z
  have hright := weightedMovingHeatGeneratorL2CLM_coe_ae
    (eta := eta) (c := c) (add_pos hr hq) Z
  filter_upwards [houter, hright] with x hxOuter hxRight
  rw [hxOuter, hxRight]
  have hreplace :
      (∫ y : ℝ,
          weightedMovingHeatGeneratorKernel eta c r x y *
            (((weightedMovingHeatL2Fun eta c q hq Z : WholeLineRealL2) :
              ℝ → ℝ) y)) =
        ∫ y : ℝ,
          weightedMovingHeatGeneratorKernel eta c r x y *
            weightedMovingHeatEta eta c q (Z : ℝ → ℝ) y := by
    apply integral_congr_ae
    filter_upwards [hinner] with y hy
    rw [hy]
  rw [hreplace]
  unfold weightedMovingHeatEta
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGeneratorKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun y z : ℝ => J (y, z))
    (weightedMovingHeatGeneratorKernel_comp_integrable
      (eta := eta) (c := c) (x := x) hr hq Z)
  rw [show
      (∫ y : ℝ,
          weightedMovingHeatGeneratorKernel eta c r x y *
            (weightedMovingHeatGrowth eta c q *
              ∫ z : ℝ,
                weightedMovingHeatMarkovKernel eta c q y z * Z z)) =
        weightedMovingHeatGrowth eta c q *
          ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show
        (∫ z : ℝ, J (y, z)) =
          weightedMovingHeatGeneratorKernel eta c r x y *
            ∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z * Z z by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      ring]
    ring]
  rw [hswap]
  rw [show
      weightedMovingHeatGrowth eta c q *
          (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatGeneratorKernel eta c (r + q) x z * Z z by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const, ← mul_assoc,
      weightedMovingHeatGeneratorKernel_convolution_add hr hq]]
/-- Totalized generator-shift law at nonnegative later times. -/
theorem weightedMovingHeatL2Generator_comp_semigroup_add
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) :
    (weightedMovingHeatL2Generator eta c r).comp
        (weightedMovingHeatL2Semigroup eta c q) =
      weightedMovingHeatL2Generator eta c (r + q) := by
  rcases hq.eq_or_lt with hq0 | hq
  · subst q
    rw [weightedMovingHeatL2Semigroup_zero, add_zero]
    ext Z
    rfl
  · rw [weightedMovingHeatL2Generator_of_pos hr,
      weightedMovingHeatL2Semigroup_of_pos hq,
      weightedMovingHeatL2Generator_of_pos (add_pos hr hq)]
    exact weightedMovingHeatGeneratorL2CLM_comp_heat hr hq
/-- Pointwise positive-time derivative of the full weighted moving heat
kernel. -/
theorem weightedMovingHeatFullKernel_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => weightedMovingHeatFullKernel eta c s z)
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t)) t := by
  let d : ℝ := c - 2 * eta
  let lam : ℝ := eta ^ 2 - c * eta
  let w : ℝ → ℝ := fun s => z + d * s
  let coeff : ℝ → ℝ := fun s => 1 / Real.sqrt (4 * Real.pi * s)
  let arg : ℝ → ℝ := fun s => -(w s) ^ 2 / (4 * s)
  have hw : HasDerivAt w d t := by
    dsimp [w]
    refine ((hasDerivAt_const t z).add ((hasDerivAt_id t).const_mul d)).congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    refine ((hasDerivAt_id t).const_mul (4 * Real.pi)).congr_deriv ?_
    ring
  have hlin0 : 4 * Real.pi * t ≠ 0 := by positivity
  have hsqrt := hlin.sqrt hlin0
  have hsqrt0 : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
  have hcoeff0 := (hasDerivAt_const t (1 : ℝ)).div hsqrt hsqrt0
  have hcoeff : HasDerivAt coeff
      (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) t := by
    dsimp [coeff]
    refine hcoeff0.congr_deriv ?_
    have hsquare : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t :=
      Real.sq_sqrt (by positivity)
    have hsquare' : Real.sqrt (t * 4 * Real.pi) ^ 2 = 4 * Real.pi * t := by
      rw [show t * 4 * Real.pi = 4 * Real.pi * t by ring]
      exact hsquare
    rw [hsquare]
    field_simp
    ring
  have hnum := (hw.pow 2).neg
  have hden : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    refine ((hasDerivAt_id t).const_mul 4).congr_deriv ?_
    ring
  have ht4 : 4 * t ≠ 0 := by positivity
  have harg0 := hnum.div hden ht4
  have harg : HasDerivAt arg
      ((w t) ^ 2 / (4 * t ^ 2) - d * (w t) / (2 * t)) t := by
    dsimp [arg]
    refine harg0.congr_deriv ?_
    dsimp [w]
    norm_num
    field_simp [ne_of_gt ht]
    ring
  have hheat0 := hcoeff.mul harg.exp
  have hheat1 := hheat0.congr_of_eventuallyEq (show
      (fun s => heatKernel s (w s)) =ᶠ[nhds t]
        coeff * fun s => Real.exp (arg s) by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rfl)
  have hheat : HasDerivAt (fun s => heatKernel s (w s))
      (heatKernel t (w t) *
        ((w t) ^ 2 / (4 * t ^ 2) - 1 / (2 * t) - d * (w t) / (2 * t))) t := by
    apply hheat1.congr_deriv
    unfold heatKernel
    dsimp [coeff, arg]
    field_simp [ne_of_gt ht]
    ring
  have hgrowth : HasDerivAt (fun s : ℝ => Real.exp (lam * s))
      (lam * Real.exp (lam * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      ((hasDerivAt_id t).const_mul lam).exp
  have hprod := hgrowth.mul hheat
  dsimp [weightedMovingHeatFullKernel, weightedMovingHeatGeneratorBase,
    weightedMovingHeatGrowth]
  apply hprod.congr_deriv
  dsimp [lam, d, w] at hprod ⊢
  rw [Chemotaxis.IntervalNeumannFullKernel.deriv_deriv_heatKernel ht]
  rw [deriv_heatKernel ht]
  field_simp [ne_of_gt ht]
  ring
/-- The scalar full-kernel difference quotients converge to the generator in
`L¹(ℝ)`. -/
theorem weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
    {eta c t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun s : ℝ => ∫ z : ℝ,
        |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s -
          weightedMovingHeatGeneratorBase eta c t
            (z + (c - 2 * eta) * t)|)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
  rcases weightedMovingHeatFullGenerator_local_integrable_bound
      (eta := eta) (c := c) ht with ⟨C, hC, hbaseInt, hgenBound⟩
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGeneratorBase eta c t
      (z + (c - 2 * eta) * t)
  let base : ℝ → ℝ := fun z =>
    C * Real.exp (-(1 / (24 * t)) * z ^ 2)
  let bound : ℝ → ℝ := fun z => 2 * base z
  let F : ℝ → ℝ → ℝ := fun s z =>
    |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z|
  have htball : t ∈ Metric.ball t (t / 2) :=
    Metric.mem_ball_self (half_pos ht)
  have hFmeas : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      AEStronglyMeasurable (F s) volume := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hs
    have hdist := Metric.mem_ball.mp hs
    rw [Real.dist_eq] at hdist
    have hspos : 0 < s := by linarith [(abs_lt.mp hdist).1]
    have hBs : Continuous (weightedMovingHeatFullKernel eta c s) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hBt : Continuous (weightedMovingHeatFullKernel eta c t) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hG : Continuous G := by
      dsimp [G]
      exact (weightedMovingHeatGeneratorBase_continuous
        (eta := eta) (c := c) ht).comp
          (continuous_id.add continuous_const)
    dsimp [F]
    simp only [slope_def_module, smul_eq_mul]
    exact ((continuous_const.mul (hBs.sub hBt)).sub hG).abs.aestronglyMeasurable
  have hboundEventually : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ∀ᵐ z ∂volume, ‖F s z‖ ≤ bound z := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds t (half_pos ht)),
      self_mem_nhdsWithin] with s hs hsne
    have hst : s ≠ t := by simpa using hsne
    filter_upwards with z
    have hderiv : ∀ q ∈ Metric.ball t (t / 2),
        HasDerivWithinAt
          (fun a => weightedMovingHeatFullKernel eta c a z)
          (weightedMovingHeatGeneratorBase eta c q
            (z + (c - 2 * eta) * q))
          (Metric.ball t (t / 2)) q := by
      intro q hq
      have hdist := Metric.mem_ball.mp hq
      rw [Real.dist_eq] at hdist
      have hqpos : 0 < q := by linarith [(abs_lt.mp hdist).1]
      exact (weightedMovingHeatFullKernel_hasDerivAt
        (eta := eta) (c := c) hqpos z).hasDerivWithinAt
    have hmvt := (convex_ball t (t / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a => weightedMovingHeatFullKernel eta c a z)
      (f' := fun q => weightedMovingHeatGeneratorBase eta c q
        (z + (c - 2 * eta) * q))
      (C := base z) hderiv
      (fun q hq => by
        rw [Real.norm_eq_abs]
        exact hgenBound q hq z)
      htball hs
    have hslope :
        ‖slope (fun q => weightedMovingHeatFullKernel eta c q z) t s‖ ≤
          base z := by
      have hapos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
        inv_mul_le_iff₀ hapos]
      simpa only [Real.norm_eq_abs, mul_comm] using hmvt
    have hGz : |G z| ≤ base z := by
      dsimp [G, base]
      exact hgenBound t htball z
    dsimp [F, bound]
    rw [abs_abs]
    calc
      |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z| ≤
          |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s| +
            |G z| := abs_sub _ _
      _ ≤ base z + base z := by
        exact add_le_add (by simpa only [Real.norm_eq_abs] using hslope) hGz
      _ = 2 * base z := by ring
  have hboundInt : Integrable bound volume := by
    dsimp [bound, base]
    exact hbaseInt.const_mul 2
  have hlim : ∀ᵐ z ∂volume,
      Tendsto (fun s => F s z) (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    filter_upwards with z
    have hslope := (weightedMovingHeatFullKernel_hasDerivAt
      (eta := eta) (c := c) ht z).tendsto_slope
    have hsub := hslope.sub_const
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t))
    have habs := hsub.abs
    simpa only [F, G, sub_self, abs_zero] using habs
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := nhdsWithin t ({t}ᶜ))
    (F := F) (f := fun _ : ℝ => (0 : ℝ))
    bound hFmeas hboundEventually hboundInt hlim
  simpa only [F, G, integral_zero] using hDCT
/-- At every positive time, the totalized weighted moving heat family is
differentiable in operator norm and its derivative is the concrete Gaussian
generator. -/
theorem weightedMovingHeatL2Semigroup_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s)
      (weightedMovingHeatL2Generator eta c t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmass : Tendsto
      (weightedMovingHeatFullKernelSlopeErrorMass eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    exact (weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
              (eta := eta) (c := c) ht)
  have hupper : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ‖slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t‖ ≤
        weightedMovingHeatFullKernelSlopeErrorMass eta c t s := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hsball
    have hdist := Metric.mem_ball.mp hsball
    rw [Real.dist_eq] at hdist
    have hs : 0 < s := by
      linarith [(abs_lt.mp hdist).1]
    let hE := weightedMovingHeatSlopeErrorSchurData eta c t s ht hs
    have hEq :
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
            weightedMovingHeatL2Generator eta c t = hE.toCLM := by
      simp only [slope_def_module]
      rw [weightedMovingHeatL2Semigroup_of_pos hs,
        weightedMovingHeatL2Semigroup_of_pos ht,
        weightedMovingHeatL2Generator_of_pos ht]
      exact (weightedMovingHeatSlopeErrorSchurData_toCLM_eq ht hs).symm
    rw [hEq]
    exact hE.toCLM_norm_le
  have herr : Tendsto
      (fun s : ℝ =>
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      hupper hmass
  simpa only [sub_add_cancel, zero_add] using
    herr.add_const (weightedMovingHeatL2Generator eta c t)
/-- Evaluation of the operator-norm derivative gives the positive-time
generator law for every whole-line `L²` datum. -/
theorem weightedMovingHeatL2Semigroup_orbit_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s Z)
      (weightedMovingHeatL2Generator eta c t Z) t := by
  simpa using
    (weightedMovingHeatL2Semigroup_hasDerivAt
      (eta := eta) (c := c) ht).clm_apply (hasDerivAt_const t Z)
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeatL2_generatorDuhamel_truncated_tendsto
    {eta c h t theta C H : ℝ}
    (htheta : 0 < theta) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    {eps : ℕ → ℝ}
    (heps_pos : ∀ n, 0 < eps n)
    (hepsh : ∀ n, eps n ≤ h)
    (heps : Tendsto eps atTop (𝓝 0))
    {F : ℝ → WholeLineRealL2}
    (hA : ∀ r ∈ Ioc (0 : ℝ) h,
      ‖weightedMovingHeatL2Generator eta c r‖ ≤ C * r ^ (-(1 : ℝ)))
    (hF : ∀ r ∈ Icc (0 : ℝ) h,
      ‖F (t - r) - F t‖ ≤ H * r ^ theta)
    (hmeas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r
        (F (t - r) - F t))
      (volume.restrict (uIoc (0 : ℝ) h)))
    (hfull : ∀ n, IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
      volume (eps n) h)
    (hconst : ∀ n, IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r (F t))
      volume (eps n) h)
    (horbit : ∀ n, ∀ r ∈ Icc (eps n) h,
      HasDerivAt
        (fun q => weightedMovingHeatL2Semigroup eta c q (F t))
        (weightedMovingHeatL2Generator eta c r (F t)) r)
    (hSzero : Tendsto
      (fun n => weightedMovingHeatL2Semigroup eta c (eps n) (F t))
      atTop (𝓝 (F t))) :
    Tendsto
      (fun n => ∫ r in eps n..h,
        weightedMovingHeatL2Generator eta c r (F (t - r)))
      atTop
      (𝓝 ((∫ r in (0 : ℝ)..h,
        weightedMovingHeatL2Generator eta c r
          (F (t - r) - F t)) +
        (weightedMovingHeatL2Semigroup eta c h - 1) (F t))) := by
  have hrem : IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r
        (F (t - r) - F t)) volume 0 h := by
    exact intervalIntegrable_generator_holder_remainder
      htheta hh hC hH hA hF hmeas
  exact tendsto_truncated_generator_duhamel_integral
    hh heps_pos hepsh heps hrem hfull hconst horbit hSzero
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A constant pointwise norm bound gives the sharp interval-length bound
for a Bochner interval integral. -/
theorem intervalIntegral_norm_le_const_mul_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} (hab : a ≤ b) {G : ℝ → E}
    (hG : ∀ q ∈ Set.Icc a b, ‖G q‖ ≤ C) :
    ‖∫ q in a..b, G q‖ ≤ C * (b - a) := by
  have hraw := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := G) (C := C) (a := a) (b := b) (fun q hq => by
      apply hG q
      rw [Set.uIoc_of_le hab] at hq
      exact ⟨hq.1.le, hq.2⟩)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hraw
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A positive generator regularization commutes through the full mild
candidate.  The only analytic premise is Bochner integrability of the
original heat history; boundedness of the regularizing continuous linear map
then supplies integrability after applying it. -/
theorem weightedMovingHeatL2Generator_apply_fullGeneratorCandidate
    {eta c a t eps : ℝ} (hat : a ≤ t) (heps : 0 < eps)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hhist : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t) :
    weightedMovingHeatL2Generator eta c eps
        (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t) =
      weightedMovingHeatL2Generator eta c (eps + (t - a)) Z₀ +
        ∫ q in a..t,
          weightedMovingHeatL2Generator eta c (eps + (t - q)) (F q) := by
  let Aeps : WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
    weightedMovingHeatL2Generator eta c eps
  have hhom :
      Aeps (weightedMovingHeatL2Semigroup eta c (t - a) Z₀) =
        weightedMovingHeatL2Generator eta c (eps + (t - a)) Z₀ := by
    have hcomp := weightedMovingHeatL2Generator_comp_semigroup_add
      (eta := eta) (c := c) heps (sub_nonneg.mpr hat)
    exact DFunLike.congr_fun hcomp Z₀
  have hcommute := Aeps.intervalIntegral_comp_comm hhist
  have hint :
      Aeps (∫ q in a..t,
          weightedMovingHeatL2Semigroup eta c (t - q) (F q)) =
        ∫ q in a..t,
          weightedMovingHeatL2Generator eta c (eps + (t - q)) (F q) := by
    rw [← hcommute]
    apply intervalIntegral.integral_congr
    intro q hq
    have hqt : q ≤ t := by
      rw [uIcc_of_le hat] at hq
      exact hq.2
    have hcomp := weightedMovingHeatL2Generator_comp_semigroup_add
      (eta := eta) (c := c) heps (sub_nonneg.mpr hqt)
    exact DFunLike.congr_fun hcomp (F q)
  unfold weightedMovingHeatFullGeneratorCandidate
  rw [map_add, hhom, hint]
/-- Time reversal rewrites the shifted generator history in its native lag
coordinate.  This is the coordinate used by the endpoint cancellation
theorem. -/
theorem intervalIntegral_weightedMovingHeatL2Generator_shift_eq_lag
    {eta c a t eps : ℝ} {F : ℝ → WholeLineRealL2} :
    (∫ q in a..t,
        weightedMovingHeatL2Generator eta c (eps + (t - q)) (F q)) =
      ∫ r in (0 : ℝ)..t - a,
        weightedMovingHeatL2Generator eta c (eps + r) (F (t - r)) := by
  let G : ℝ → WholeLineRealL2 := fun r =>
    weightedMovingHeatL2Generator eta c (eps + r) (F (t - r))
  have hchange := intervalIntegral.integral_comp_sub_left
    (f := G) (a := a) (b := t) t
  simpa only [G, sub_sub_cancel, sub_self] using hchange
/-- Lag-coordinate form of positive generator regularization of the full
mild candidate. -/
theorem weightedMovingHeatL2Generator_apply_fullGeneratorCandidate_lag
    {eta c a t eps : ℝ} (hat : a ≤ t) (heps : 0 < eps)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hhist : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t) :
    weightedMovingHeatL2Generator eta c eps
        (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t) =
      weightedMovingHeatL2Generator eta c (eps + (t - a)) Z₀ +
        ∫ r in (0 : ℝ)..t - a,
          weightedMovingHeatL2Generator eta c (eps + r) (F (t - r)) := by
  rw [weightedMovingHeatL2Generator_apply_fullGeneratorCandidate
    hat heps hhist]
  rw [intervalIntegral_weightedMovingHeatL2Generator_shift_eq_lag]
/-- Translating the positive generator regularization from the lag variable
to the generator-time variable.  The forcing acquires the matching forward
time shift `eps`. -/
theorem intervalIntegral_weightedMovingHeatL2Generator_add_lag_eq_shift
    {eta c h t eps : ℝ} {F : ℝ → WholeLineRealL2} :
    (∫ r in (0 : ℝ)..h,
        weightedMovingHeatL2Generator eta c (eps + r) (F (t - r))) =
      ∫ q in eps..h + eps,
        weightedMovingHeatL2Generator eta c q (F (t + eps - q)) := by
  let G : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Generator eta c q (F (t + eps - q))
  have hchange := intervalIntegral.integral_comp_add_right
    (f := G) (a := (0 : ℝ)) (b := h) eps
  have hleft : (fun r : ℝ => G (r + eps)) = fun r =>
      weightedMovingHeatL2Generator eta c (eps + r) (F (t - r)) := by
    funext r
    dsimp only [G]
    congr 2 <;> ring
  rw [hleft] at hchange
  simpa only [G, zero_add] using hchange
/-- Exact decomposition of a shifted generator history into the native
truncated history, the forcing-translation error, and the short upper tail.
This is the algebraic bridge missing from the unshifted endpoint-cancellation
theorem. -/
theorem intervalIntegral_weightedMovingHeatL2Generator_shift_decomposition
    {eta c h t eps : ℝ} (heps : 0 ≤ eps) (hepsh : eps ≤ h)
    {F : ℝ → WholeLineRealL2}
    (hfull : IntervalIntegrable
      (fun q => weightedMovingHeatL2Generator eta c q
        (F (t + eps - q))) volume eps (h + eps))
    (hbase : IntervalIntegrable
      (fun q => weightedMovingHeatL2Generator eta c q
        (F (t - q))) volume eps h) :
    (∫ q in eps..h + eps,
        weightedMovingHeatL2Generator eta c q (F (t + eps - q))) =
      (∫ q in eps..h,
          weightedMovingHeatL2Generator eta c q (F (t - q))) +
        (∫ q in eps..h,
          weightedMovingHeatL2Generator eta c q
            (F (t + eps - q) - F (t - q))) +
        ∫ q in h..h + eps,
          weightedMovingHeatL2Generator eta c q (F (t + eps - q)) := by
  let Full : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Generator eta c q (F (t + eps - q))
  let Base : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Generator eta c q (F (t - q))
  let Err : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Generator eta c q
      (F (t + eps - q) - F (t - q))
  have hepsTop : eps ≤ h + eps := by linarith
  have hhTop : h ≤ h + eps := by linarith
  have hfullHead : IntervalIntegrable Full volume eps h := by
    apply hfull.mono_set
    rw [Set.uIcc_of_le hepsTop, Set.uIcc_of_le hepsh]
    exact Set.Icc_subset_Icc_right hhTop
  have hfullTail : IntervalIntegrable Full volume h (h + eps) := by
    apply hfull.mono_set
    rw [Set.uIcc_of_le hepsTop, Set.uIcc_of_le hhTop]
    exact Set.Icc_subset_Icc_left hepsh
  have herr : IntervalIntegrable Err volume eps h := by
    have hsub : IntervalIntegrable (fun q => Full q - Base q)
        volume eps h := hfullHead.sub hbase
    apply hsub.congr
    intro q _hq
    dsimp only [Err, Full, Base]
    rw [map_sub]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    hfullHead hfullTail
  have hhead : (∫ q in eps..h, Full q) =
      (∫ q in eps..h, Base q) + ∫ q in eps..h, Err q := by
    have hadd := intervalIntegral.integral_add hbase herr
    rw [← hadd]
    apply intervalIntegral.integral_congr
    intro q _hq
    dsimp only [Full, Base, Err]
    rw [map_sub]
    abel
  dsimp only [Full, Base, Err] at hsplit hhead ⊢
  rw [← hsplit, hhead]
/-- The forcing-translation error in the shifted generator history has the
expected `eps^theta * log (h/eps)` bound. -/
theorem intervalIntegral_weightedMovingHeatL2Generator_translation_error_norm_le
    {eta c h t eps theta C H : ℝ}
    (hh : 0 < h) (heps : 0 < eps) (hepsh : eps ≤ h)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    {F : ℝ → WholeLineRealL2}
    (hA : ∀ q ∈ Set.Ioc (0 : ℝ) h,
      ‖weightedMovingHeatL2Generator eta c q‖ ≤ C * q⁻¹)
    (hF : ∀ q ∈ Set.Icc eps h,
      ‖F (t + eps - q) - F (t - q)‖ ≤ H * eps ^ theta)
    (herr : IntervalIntegrable
      (fun q => weightedMovingHeatL2Generator eta c q
        (F (t + eps - q) - F (t - q))) volume eps h) :
    ‖∫ q in eps..h,
        weightedMovingHeatL2Generator eta c q
          (F (t + eps - q) - F (t - q))‖ ≤
      C * H * eps ^ theta * Real.log (h / eps) := by
  let M : ℝ := C * H * eps ^ theta
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hinv : IntervalIntegrable (fun q : ℝ => q⁻¹) volume eps h := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro q hq
      rw [Set.uIcc_of_le hepsh] at hq
      exact ne_of_gt (heps.trans_le hq.1)
    · exact continuous_id.continuousOn
  have hmajor : IntervalIntegrable (fun q : ℝ => M * q⁻¹)
      volume eps h := hinv.const_mul M
  have hpoint : ∀ q ∈ Set.Icc eps h,
      ‖weightedMovingHeatL2Generator eta c q
        (F (t + eps - q) - F (t - q))‖ ≤ M * q⁻¹ := by
    intro q hq
    have hqpos : 0 < q := heps.trans_le hq.1
    have hAnorm := hA q ⟨hqpos, hq.2⟩
    have happly := (weightedMovingHeatL2Generator eta c q).le_opNorm
      (F (t + eps - q) - F (t - q))
    calc
      ‖weightedMovingHeatL2Generator eta c q
          (F (t + eps - q) - F (t - q))‖ ≤
          ‖weightedMovingHeatL2Generator eta c q‖ *
            ‖F (t + eps - q) - F (t - q)‖ := happly
      _ ≤ (C * q⁻¹) * (H * eps ^ theta) := by
        exact mul_le_mul hAnorm (hF q hq) (norm_nonneg _)
          (mul_nonneg hC (inv_nonneg.mpr hqpos.le))
      _ = M * q⁻¹ := by
        dsimp only [M]
        ring
  calc
    ‖∫ q in eps..h,
        weightedMovingHeatL2Generator eta c q
          (F (t + eps - q) - F (t - q))‖ ≤
        ∫ q in eps..h,
          ‖weightedMovingHeatL2Generator eta c q
            (F (t + eps - q) - F (t - q))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hepsh
    _ ≤ ∫ q in eps..h, M * q⁻¹ :=
      intervalIntegral.integral_mono_on hepsh herr.norm hmajor hpoint
    _ = M * ∫ q in eps..h, q⁻¹ := by
      rw [intervalIntegral.integral_const_mul]
    _ = C * H * eps ^ theta * Real.log (h / eps) := by
      rw [integral_inv_of_pos heps hh]
/-- A positive Hölder power absorbs the logarithmic loss produced by the
shifted generator history. -/
theorem rpow_mul_log_div_le_half_power
    {h eps theta : ℝ} (hh : 0 < h) (heps : 0 < eps)
    (htheta : 0 < theta) :
    eps ^ theta * Real.log (h / eps) ≤
      (2 / theta) * h ^ (theta / 2) * eps ^ (theta / 2) := by
  let d : ℝ := theta / 2
  have hd : 0 < d := by dsimp only [d]; linarith
  have hratio : 0 ≤ h / eps := div_nonneg hh.le heps.le
  have hlog := Real.log_le_rpow_div hratio hd
  have hepspow : 0 ≤ eps ^ theta := Real.rpow_nonneg heps.le _
  calc
    eps ^ theta * Real.log (h / eps) ≤
        eps ^ theta * ((h / eps) ^ d / d) :=
      mul_le_mul_of_nonneg_left hlog hepspow
    _ = (2 / theta) * h ^ (theta / 2) * eps ^ (theta / 2) := by
      have hepsd : eps ^ d ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos heps d)
      have hdne : d ≠ 0 := ne_of_gt hd
      rw [Real.div_rpow hh.le heps.le]
      dsimp only [d]
      field_simp [hdne, hepsd]
      rw [show theta = theta / 2 + theta / 2 by ring,
        Real.rpow_add heps]
      ring_nf
/-- The short upper tail created by translating the regularized generator
history is linear in the translation length. -/
theorem intervalIntegral_weightedMovingHeatL2Generator_upper_tail_norm_le
    {eta c h eps T C K : ℝ}
    (hh : 0 < h) (heps : 0 ≤ eps) (hhT : h + eps ≤ T)
    (hC : 0 ≤ C)
    {F : ℝ → WholeLineRealL2} {t : ℝ}
    (hA : ∀ q ∈ Set.Ioc (0 : ℝ) T,
      ‖weightedMovingHeatL2Generator eta c q‖ ≤ C * q⁻¹)
    (hF : ∀ q ∈ Set.Icc h (h + eps), ‖F (t + eps - q)‖ ≤ K) :
    ‖∫ q in h..h + eps,
        weightedMovingHeatL2Generator eta c q (F (t + eps - q))‖ ≤
      C * h⁻¹ * K * eps := by
  have hpoint : ∀ q ∈ Set.Icc h (h + eps),
      ‖weightedMovingHeatL2Generator eta c q (F (t + eps - q))‖ ≤
        C * h⁻¹ * K := by
    intro q hq
    have hqpos : 0 < q := hh.trans_le hq.1
    have hqT : q ≤ T := hq.2.trans hhT
    have hAnorm := hA q ⟨hqpos, hqT⟩
    have hinv : q⁻¹ ≤ h⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hh hq.1
    have hAcoarse :
        ‖weightedMovingHeatL2Generator eta c q‖ ≤ C * h⁻¹ :=
      hAnorm.trans (mul_le_mul_of_nonneg_left hinv hC)
    calc
      ‖weightedMovingHeatL2Generator eta c q (F (t + eps - q))‖ ≤
          ‖weightedMovingHeatL2Generator eta c q‖ *
            ‖F (t + eps - q)‖ :=
        (weightedMovingHeatL2Generator eta c q).le_opNorm _
      _ ≤ (C * h⁻¹) * K := by
        exact mul_le_mul hAcoarse (hF q hq) (norm_nonneg _)
          (mul_nonneg hC (inv_nonneg.mpr hh.le))
      _ = C * h⁻¹ * K := rfl
  have hbound := intervalIntegral_norm_le_const_mul_sub
    (a := h) (b := h + eps) (C := C * h⁻¹ * K)
    (le_add_of_nonneg_right heps) hpoint
  simpa only [add_sub_cancel_left] using hbound
/-- Positive-time generator regularizations form a strongly continuous
orbit.  The proof factors a neighborhood of `h` through one fixed positive
generator step and the strongly continuous heat orbit. -/
theorem weightedMovingHeatL2Generator_orbit_continuousAt_of_pos
    {eta c h : ℝ} (hh : 0 < h) (Z : WholeLineRealL2) :
    ContinuousAt (fun q => weightedMovingHeatL2Generator eta c q Z) h := by
  let r : ℝ := h / 2
  let A : WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
    weightedMovingHeatL2Generator eta c r
  have hr : 0 < r := by dsimp only [r]; linarith
  have hshift : ContinuousAt (fun q : ℝ => q - r) h :=
    continuousAt_id.sub continuousAt_const
  have hlag : h - r = r := by dsimp only [r]; ring
  have hS : ContinuousAt
      (fun q => weightedMovingHeatL2Semigroup eta c (q - r) Z) h := by
    have horbit :=
      (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
        (eta := eta) (c := c) hr Z).continuousAt
    have hshift' := hshift
    change Tendsto (fun q : ℝ => q - r) (𝓝 h) (𝓝 (h - r)) at hshift'
    rw [hlag] at hshift'
    have hc := Filter.Tendsto.comp horbit hshift'
    change Tendsto
      (fun q => weightedMovingHeatL2Semigroup eta c (q - r) Z)
      (𝓝 h) (𝓝 (weightedMovingHeatL2Semigroup eta c r Z)) at hc
    change Tendsto
      (fun q => weightedMovingHeatL2Semigroup eta c (q - r) Z)
      (𝓝 h) (𝓝 (weightedMovingHeatL2Semigroup eta c (h - r) Z))
    rw [hlag]
    exact hc
  have hfixed : ContinuousAt
      (fun q => A (weightedMovingHeatL2Semigroup eta c (q - r) Z)) h :=
    A.continuous.continuousAt.comp hS
  have hevent : ∀ᶠ q : ℝ in 𝓝 h, r < q := Ioi_mem_nhds (by
    dsimp only [r]
    linarith)
  have heq : (fun q => A
      (weightedMovingHeatL2Semigroup eta c (q - r) Z)) =ᶠ[𝓝 h]
      fun q => weightedMovingHeatL2Generator eta c q Z := by
    filter_upwards [hevent] with q hq
    have hqr : 0 ≤ q - r := sub_nonneg.mpr hq.le
    have hcomp := weightedMovingHeatL2Generator_comp_semigroup_add
      (eta := eta) (c := c) hr hqr
    have happ := DFunLike.congr_fun hcomp Z
    dsimp only [A]
    simpa only [ContinuousLinearMap.comp_apply,
      show r + (q - r) = q by ring] using happ
  exact hfixed.congr_of_eventuallyEq heq.symm
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A strongly measurable, uniformly bounded Banach-valued section on a
compact interval is interval integrable. -/
theorem intervalIntegrable_of_aestronglyMeasurable_Icc_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hbound : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ M) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  apply IntegrableOn.of_bound measure_Icc_lt_top hmeas M
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hbound x hx
end Chemotaxis.Paper1
end
end

open Filter MeasureTheory Set Topology
open scoped Interval
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {eta c a t theta H K : ℝ}
    (hat : a < t) (htheta : 0 < theta)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hFbound : ∀ s ∈ Set.Icc a t, ‖F s‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a t, ∀ q ∈ Set.Icc a t,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hhist : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hbase_meas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
      (volume.restrict (Set.Ioc (0 : ℝ) (t - a))))
    {eps : ℕ → ℝ}
    (heps_pos : ∀ n, 0 < eps n)
    (hepsh : ∀ n, eps n ≤ t - a)
    (heps : Tendsto eps atTop (nhds 0))
    (hshift_meas : ∀ n, AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r
        (F (t + eps n - r)))
      (volume.restrict (Set.Icc (eps n) (t - a + eps n)))) :
    Tendsto
      (fun n => weightedMovingHeatL2Generator eta c (eps n)
        (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t))
      atTop
      (nhds (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F)) := by
  let h : ℝ := t - a
  let C : ℝ := weightedMovingHeatGeneratorHorizonConst eta c (2 * h)
  let L : WholeLineRealL2 :=
    (∫ r in (0 : ℝ)..h,
        weightedMovingHeatL2Generator eta c r (F (t - r) - F t)) +
      (weightedMovingHeatL2Semigroup eta c h - 1) (F t)
  let Hom : ℕ → WholeLineRealL2 := fun n =>
    weightedMovingHeatL2Generator eta c (eps n + h) Z₀
  let Base : ℕ → WholeLineRealL2 := fun n =>
    ∫ r in eps n..h,
      weightedMovingHeatL2Generator eta c r (F (t - r))
  let Err : ℕ → WholeLineRealL2 := fun n =>
    ∫ r in eps n..h,
      weightedMovingHeatL2Generator eta c r
        (F (t + eps n - r) - F (t - r))
  let Tail : ℕ → WholeLineRealL2 := fun n =>
    ∫ r in h..h + eps n,
      weightedMovingHeatL2Generator eta c r (F (t + eps n - r))
  have hh : 0 < h := by
    dsimp only [h]
    linarith
  have hh0 : 0 ≤ h := hh.le
  have h2h0 : 0 ≤ 2 * h := by positivity
  have hC : 0 ≤ C := by
    exact weightedMovingHeatGeneratorHorizonConst_nonneg h2h0
  have hA : ∀ r ∈ Set.Ioc (0 : ℝ) (2 * h),
      ‖weightedMovingHeatL2Generator eta c r‖ ≤ C * r⁻¹ := by
    intro r hr
    have hraw := weightedMovingHeatL2Generator_norm_le_horizon
      eta c (2 * h) r hr
    simpa only [C, Real.rpow_neg_one] using hraw
  have hbase_int : ∀ n, IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
      volume (eps n) h := by
    intro n
    have henh : eps n ≤ h := by simpa only [h] using hepsh n
    have hmeas : AEStronglyMeasurable
        (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
        (volume.restrict (Set.Icc (eps n) h)) := by
      apply hbase_meas.mono_measure
      apply Measure.restrict_mono
      · intro r hr
        exact ⟨(heps_pos n).trans_le hr.1, hr.2⟩
      · exact le_rfl
    apply intervalIntegrable_of_aestronglyMeasurable_Icc_of_norm_le
      henh hmeas
    · intro r hr
      have hrpos : 0 < r := (heps_pos n).trans_le hr.1
      have hr2h : r ≤ 2 * h := hr.2.trans (by linarith [hh])
      have htime : t - r ∈ Set.Icc a t := by
        constructor <;> dsimp only [h] at hr ⊢ <;> linarith [hr.1, hr.2]
      have hopen := (weightedMovingHeatL2Generator eta c r).le_opNorm
        (F (t - r))
      calc
        ‖weightedMovingHeatL2Generator eta c r (F (t - r))‖ ≤
            ‖weightedMovingHeatL2Generator eta c r‖ * ‖F (t - r)‖ := hopen
        _ ≤ (C * r⁻¹) * K := by
          exact mul_le_mul (hA r ⟨hrpos, hr2h⟩)
            (hFbound (t - r) htime) (norm_nonneg _)
            (mul_nonneg hC (inv_nonneg.mpr hrpos.le))
        _ ≤ (C * (eps n)⁻¹) * K := by
          have hinv : r⁻¹ ≤ (eps n)⁻¹ := by
            simpa only [one_div] using
              one_div_le_one_div_of_le (heps_pos n) hr.1
          gcongr
  have hshift_int : ∀ n, IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r
        (F (t + eps n - r)))
      volume (eps n) (h + eps n) := by
    intro n
    have henh : eps n ≤ h := by simpa only [h] using hepsh n
    have horder : eps n ≤ h + eps n := by linarith [hh]
    apply intervalIntegrable_of_aestronglyMeasurable_Icc_of_norm_le
      horder (hshift_meas n)
    · intro r hr
      have hrpos : 0 < r := (heps_pos n).trans_le hr.1
      have hr2h : r ≤ 2 * h := by linarith [hr.2, henh]
      have htime : t + eps n - r ∈ Set.Icc a t := by
        constructor
        · dsimp only [h] at hr henh ⊢
          linarith [hr.2]
        · linarith [hr.1]
      calc
        ‖weightedMovingHeatL2Generator eta c r (F (t + eps n - r))‖ ≤
            ‖weightedMovingHeatL2Generator eta c r‖ *
              ‖F (t + eps n - r)‖ :=
          (weightedMovingHeatL2Generator eta c r).le_opNorm _
        _ ≤ (C * r⁻¹) * K := by
          exact mul_le_mul (hA r ⟨hrpos, hr2h⟩)
            (hFbound (t + eps n - r) htime) (norm_nonneg _)
            (mul_nonneg hC (inv_nonneg.mpr hrpos.le))
        _ ≤ (C * (eps n)⁻¹) * K := by
          have hinv : r⁻¹ ≤ (eps n)⁻¹ := by
            simpa only [one_div] using
              one_div_le_one_div_of_le (heps_pos n) hr.1
          gcongr
  have hconst_cont : ContinuousOn
      (fun r => weightedMovingHeatL2Generator eta c r (F t))
      (Set.Ioc (0 : ℝ) h) := by
    intro r hr
    exact (weightedMovingHeatL2Generator_orbit_continuousAt_of_pos
      hr.1 (F t)).continuousWithinAt
  have hconst_meas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F t))
      (volume.restrict (Set.Ioc (0 : ℝ) h)) :=
    hconst_cont.aestronglyMeasurable measurableSet_Ioc
  have hrem_meas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r
        (F (t - r) - F t))
      (volume.restrict (Set.uIoc (0 : ℝ) h)) := by
    rw [Set.uIoc_of_le hh0]
    have hsub := hbase_meas.sub hconst_meas
    apply hsub.congr
    exact Eventually.of_forall fun r => by
      simp only [Pi.sub_apply, map_sub]
  have hconst_int : ∀ n, IntervalIntegrable
      (fun r => weightedMovingHeatL2Generator eta c r (F t))
      volume (eps n) h := by
    intro n
    have henh : eps n ≤ h := by simpa only [h] using hepsh n
    apply ContinuousOn.intervalIntegrable_of_Icc henh
    intro r hr
    exact (weightedMovingHeatL2Generator_orbit_continuousAt_of_pos
      ((heps_pos n).trans_le hr.1) (F t)).continuousWithinAt
  have horbit : ∀ n, ∀ r ∈ Set.Icc (eps n) h,
      HasDerivAt
        (fun q => weightedMovingHeatL2Semigroup eta c q (F t))
        (weightedMovingHeatL2Generator eta c r (F t)) r := by
    intro n r hr
    exact weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      ((heps_pos n).trans_le hr.1) (F t)
  have hepsWithin : Tendsto eps atTop
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨heps, ?_⟩
    exact Eventually.of_forall fun n => heps_pos n
  have hSzero : Tendsto
      (fun n => weightedMovingHeatL2Semigroup eta c (eps n) (F t))
      atTop (nhds (F t)) :=
    (weightedMovingHeatL2Semigroup_tendsto_zero eta c (F t)).comp hepsWithin
  have hFnative : ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖F (t - r) - F t‖ ≤ H * r ^ theta := by
    intro r hr
    have htime : t - r ∈ Set.Icc a t := by
      constructor <;> dsimp only [h] at hr ⊢ <;> linarith [hr.1, hr.2]
    have htmem : t ∈ Set.Icc a t := ⟨hat.le, le_rfl⟩
    simpa only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr.1] using
      hFholder (t - r) htime t htmem
  have hBase : Tendsto Base atTop (nhds L) := by
    exact weightedMovingHeatL2_generatorDuhamel_truncated_tendsto
      htheta hh0 hC hH heps_pos
      (fun n => by simpa only [h] using hepsh n) heps
      (fun r hr => by
        have hr2h : r ≤ 2 * h := hr.2.trans (by linarith [hh])
        simpa only [Real.rpow_neg_one] using hA r ⟨hr.1, hr2h⟩)
      hFnative hrem_meas hbase_int hconst_int horbit hSzero
  have hHom : Tendsto Hom atTop
      (nhds (weightedMovingHeatL2Generator eta c h Z₀)) := by
    have harg : Tendsto (fun n => eps n + h) atTop (nhds h) := by
      simpa only [zero_add] using heps.add tendsto_const_nhds
    exact (weightedMovingHeatL2Generator_orbit_continuousAt_of_pos
      hh Z₀).tendsto.comp harg
  have hErr : Tendsto Err atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B : ℕ → ℝ := fun n =>
      (C * H * ((2 / theta) * h ^ (theta / 2))) *
        (eps n) ^ (theta / 2)
    have hB : Tendsto B atTop (nhds 0) := by
      have hp : 0 < theta / 2 := by linarith
      have hrpow : Tendsto (fun n => (eps n) ^ (theta / 2))
          atTop (nhds 0) := by
        have := heps.rpow_const (Or.inr hp.le)
        simpa only [Real.zero_rpow (ne_of_gt hp)] using this
      simpa only [B, mul_zero] using
        (hrpow.const_mul (C * H * ((2 / theta) * h ^ (theta / 2))))
    apply squeeze_zero (fun n => norm_nonneg (Err n)) _ hB
    intro n
    have henh : eps n ≤ h := by simpa only [h] using hepsh n
    have htrans : ∀ r ∈ Set.Icc (eps n) h,
        ‖F (t + eps n - r) - F (t - r)‖ ≤
          H * (eps n) ^ theta := by
      intro r hr
      have hs : t + eps n - r ∈ Set.Icc a t := by
        constructor
        · dsimp only [h] at hr henh ⊢
          linarith [hr.2, heps_pos n]
        · linarith [hr.1]
      have hq : t - r ∈ Set.Icc a t := by
        constructor
        · dsimp only [h] at hr ⊢
          linarith [hr.2]
        · linarith [hr.1, heps_pos n]
      have hraw := hFholder (t + eps n - r) hs (t - r) hq
      have habs : |(t + eps n - r) - (t - r)| = eps n := by
        rw [show (t + eps n - r) - (t - r) = eps n by ring,
          abs_of_pos (heps_pos n)]
      simpa only [habs] using hraw
    have herr_int : IntervalIntegrable
        (fun r => weightedMovingHeatL2Generator eta c r
          (F (t + eps n - r) - F (t - r))) volume (eps n) h := by
      have horder : eps n ≤ h + eps n := by linarith [hh]
      have hsubset : Set.uIcc (eps n) h ⊆
          Set.uIcc (eps n) (h + eps n) := by
        intro r hr
        rw [Set.uIcc_of_le henh] at hr
        rw [Set.uIcc_of_le horder]
        exact ⟨hr.1, hr.2.trans (le_add_of_nonneg_right (heps_pos n).le)⟩
      have hsub := ((hshift_int n).mono_set hsubset).sub (hbase_int n)
      apply hsub.congr
      intro r _hr
      change
        weightedMovingHeatL2Generator eta c r (F (t + eps n - r)) -
            weightedMovingHeatL2Generator eta c r (F (t - r)) =
          weightedMovingHeatL2Generator eta c r
            (F (t + eps n - r) - F (t - r))
      rw [map_sub]
    have hlog := intervalIntegral_weightedMovingHeatL2Generator_translation_error_norm_le
      hh (heps_pos n) henh hC hH
      (F := F) (t := t)
      (fun r hr => by
        have hr2h : r ≤ 2 * h := hr.2.trans (by linarith [hh])
        simpa only [Real.rpow_neg_one] using hA r ⟨hr.1, hr2h⟩)
      htrans herr_int
    have hp := rpow_mul_log_div_le_half_power
      hh (heps_pos n) htheta
    dsimp only [Err, B]
    calc
      ‖∫ r in eps n..h,
          weightedMovingHeatL2Generator eta c r
            (F (t + eps n - r) - F (t - r))‖ ≤
          C * H * (eps n) ^ theta * Real.log (h / eps n) := hlog
      _ = C * H * ((eps n) ^ theta * Real.log (h / eps n)) := by ring
      _ ≤ C * H *
          ((2 / theta) * h ^ (theta / 2) * (eps n) ^ (theta / 2)) := by
        exact mul_le_mul_of_nonneg_left hp (mul_nonneg hC hH)
      _ = (C * H * ((2 / theta) * h ^ (theta / 2))) *
          (eps n) ^ (theta / 2) := by ring
  have hTail : Tendsto Tail atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B : ℕ → ℝ := fun n => C * h⁻¹ * K * eps n
    have hB : Tendsto B atTop (nhds 0) := by
      simpa only [B, mul_zero] using
        heps.const_mul (C * h⁻¹ * K)
    apply squeeze_zero (fun n => norm_nonneg (Tail n)) _ hB
    intro n
    have henh : eps n ≤ h := by simpa only [h] using hepsh n
    have htailF : ∀ r ∈ Set.Icc h (h + eps n),
        ‖F (t + eps n - r)‖ ≤ K := by
      intro r hr
      apply hFbound
      constructor
      · dsimp only [h] at hr ⊢
        linarith [hr.2]
      · linarith [hr.1]
    dsimp only [Tail, B]
    exact intervalIntegral_weightedMovingHeatL2Generator_upper_tail_norm_le
      hh (heps_pos n).le (by linarith [henh]) hC
      (T := 2 * h) (F := F) (t := t) hA htailF
  have hEq : ∀ n,
      weightedMovingHeatL2Generator eta c (eps n)
          (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t) =
        Hom n + (Base n + Err n + Tail n) := by
    intro n
    have henh : eps n ≤ h := by simpa only [h] using hepsh n
    have happ := weightedMovingHeatL2Generator_apply_fullGeneratorCandidate_lag
      (Z₀ := Z₀) (F := F) hat.le (heps_pos n) hhist
    have hlag := intervalIntegral_weightedMovingHeatL2Generator_add_lag_eq_shift
      (eta := eta) (c := c) (h := h) (t := t) (eps := eps n) (F := F)
    have hdecomp := intervalIntegral_weightedMovingHeatL2Generator_shift_decomposition
      (eta := eta) (c := c) (h := h) (t := t) (eps := eps n)
      (heps_pos n).le henh (hshift_int n) (hbase_int n)
    dsimp only [Hom, Base, Err, Tail]
    simpa only [h] using happ.trans (by rw [hlag, hdecomp])
  have hsum := hHom.add ((hBase.add hErr).add hTail)
  have hsum' : Tendsto
      (fun n => Hom n + (Base n + Err n + Tail n)) atTop
      (nhds (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F)) := by
    simpa only [h, L, add_zero, weightedMovingHeatFullGeneratorValue]
      using hsum
  refine hsum'.congr' ?_
  exact Eventually.of_forall fun n => (hEq n).symm
