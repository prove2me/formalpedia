-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyGlobal_coMovingRestart_ge_lowerBarrierPlateau_chiPos_scaled
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:00:50.734307+00:00
-- url     : https://prove2.me/submissions/1413baf7-d6d8-4aac-bf1e-b4c4483e7a0a

import Definitions.hex_04.hex_f3.Def_Chemotaxis_Paper1_WaveLowerRawApproxOperator
import Definitions.hex_aa.hex_93.Def_Chemotaxis_Paper1_WholeLineChiPosPlateauPersistence
import Definitions.hex_b2.hex_ac.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCoMovingComparisonNatural
import Definitions.hex_4d.hex_f3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPlateauComparisonNatural
import Mathlib
import Theorems.hex_f3.hex_22.Thm_Chemotaxis_Paper1_paperWaveOperator_lowerBarrierRaw_nonneg_chiPos_scaled
import Theorems.hex_a4.hex_25.Thm_Chemotaxis_Paper1_stationary_C1splice_le_of_approx_contact_parabolic_comparison

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem lowerBarrierRaw_deriv_eq_zero_at_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    deriv (lowerBarrierRaw κ κtilde D) (lowerBarrierXPlus κ κtilde D) = 0 := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have harg_pos : 0 < κtilde * D / κ := by positivity
  have hx :
      (κtilde - κ) * lowerBarrierXPlus κ κtilde D =
        Real.log (κtilde * D / κ) := by
    unfold lowerBarrierXPlus
    field_simp [ne_of_gt hgap]
  have hargexp :
      (κtilde * D / κ) *
        Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) = 1 := by
    have hexp :
        Real.exp
          (Real.log (κtilde * D / κ) +
            (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D)) =
          Real.exp 0 := by
      congr 1
      linarith
    simpa [Real.exp_add, Real.exp_log harg_pos] using hexp
  have hcrit :
      D * κtilde *
        Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) = κ := by
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hκ_ne] at hargexp
    convert hargexp using 1
    ring_nf
  rw [lowerBarrierRaw_deriv]
  have hexp :
      Real.exp (-κtilde * lowerBarrierXPlus κ κtilde D) =
        Real.exp (-κ * lowerBarrierXPlus κ κtilde D) *
          Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith [Real.exp_pos (-κ * lowerBarrierXPlus κ κtilde D)]
theorem lowerBarrierPlateau_continuous (κ κtilde D : ℝ) :
    Continuous (lowerBarrierPlateau κ κtilde D) := by
  unfold lowerBarrierPlateau
  exact continuous_if_le continuous_id continuous_const
    continuous_const.continuousOn
    (lowerBarrierRaw_continuous κ κtilde D).continuousOn
    (fun x hx => by rw [hx])
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem scaledUpperBarrier_le_M (κ M x : ℝ) :
    scaledUpperBarrier κ M x ≤ M :=
  min_le_left _ _
theorem InTimeWaveTrapSet.slice_cunif
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsCUnifBdd (u t) :=
  (h t ht).1
theorem InTimeWaveTrapSet.nonneg
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    0 ≤ u t x :=
  ((h t ht).2 x).1
theorem InTimeWaveTrapSet.le_scaledUpperBarrier
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    u t x ≤ scaledUpperBarrier κ M x :=
  ((h t ht).2 x).2
theorem InTimeWaveTrapSet.le_M
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    u t x ≤ M :=
  le_trans (h.le_scaledUpperBarrier ht x) (scaledUpperBarrier_le_M κ M x)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
namespace PositivePaperLemma42ExactConditions
theorem chi_lt_half
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    p.χ < (1 / 2 : ℝ) :=
  lt_of_lt_of_le h.hχ_small (min_le_left _ _)
end PositivePaperLemma42ExactConditions
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
theorem lowerBarrierPlateau_eventuallyEq_const_of_lt
    {κ κtilde D x : ℝ}
    (hx : x < lowerBarrierXPlus κ κtilde D) :
    Filter.EventuallyEq (nhds x) (lowerBarrierPlateau κ κtilde D)
      (fun _ => lowerBarrierRaw κ κtilde D
        (lowerBarrierXPlus κ κtilde D)) := by
  filter_upwards [eventually_lt_nhds hx] with y hy
  exact lowerBarrierPlateau_eq_const_of_le hy.le
theorem lowerBarrierPlateau_eventuallyEq_raw_of_gt
    {κ κtilde D x : ℝ}
    (hx : lowerBarrierXPlus κ κtilde D < x) :
    Filter.EventuallyEq (nhds x) (lowerBarrierPlateau κ κtilde D)
      (lowerBarrierRaw κ κtilde D) := by
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact lowerBarrierPlateau_eq_raw_of_xplus_lt hy
/-- The plateau and raw tail have matching first derivative at the splice. -/
theorem lowerBarrierPlateau_hasDerivAt_xplus
    {κ κtilde D : ℝ}
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    HasDerivAt (lowerBarrierPlateau κ κtilde D) 0
      (lowerBarrierXPlus κ κtilde D) := by
  let X := lowerBarrierXPlus κ κtilde D
  let P := lowerBarrierRaw κ κtilde D X
  apply (hasDerivAt_iff_tendsto_slope_left_right).2
  constructor
  · have heq :
        Filter.EventuallyEq (nhdsWithin X (Set.Iio X))
          (fun y => slope (lowerBarrierPlateau κ κtilde D) X y)
          (fun y => slope (fun _ : ℝ => P) X y) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      unfold slope
      rw [lowerBarrierPlateau_eq_const_of_le hy.le,
        lowerBarrierPlateau_eq_const_of_le (le_refl X)]
    have hconst : HasDerivAt (fun _ : ℝ => P) 0 X := hasDerivAt_const X P
    exact ((hasDerivAt_iff_tendsto_slope_left_right.mp hconst).1).congr' heq.symm
  · have heq :
        Filter.EventuallyEq (nhdsWithin X (Set.Ioi X))
          (fun y => slope (lowerBarrierPlateau κ κtilde D) X y)
          (fun y => slope (lowerBarrierRaw κ κtilde D) X y) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      unfold slope
      rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hy,
        lowerBarrierPlateau_eq_const_of_le (le_refl X)]
    have hraw : HasDerivAt (lowerBarrierRaw κ κtilde D) 0 X := by
      convert lowerBarrierRaw_hasDerivAt κ κtilde D X using 1
      rw [← lowerBarrierRaw_deriv]
      simpa [X] using
        (lowerBarrierRaw_deriv_eq_zero_at_xplus hκ hgap hD).symm
    exact ((hasDerivAt_iff_tendsto_slope_left_right.mp hraw).2).congr' heq.symm
theorem lowerBarrierPlateau_contDiffAt_two_of_ne_xplus
    {κ κtilde D x : ℝ}
    (hx : x ≠ lowerBarrierXPlus κ κtilde D) :
    ContDiffAt ℝ 2 (lowerBarrierPlateau κ κtilde D) x := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · exact (contDiff_const : ContDiff ℝ 2
      (fun _ : ℝ => lowerBarrierRaw κ κtilde D
        (lowerBarrierXPlus κ κtilde D))).contDiffAt.congr_of_eventuallyEq
        (lowerBarrierPlateau_eventuallyEq_const_of_lt hxlt)
  · have hraw : ContDiff ℝ 2 (lowerBarrierRaw κ κtilde D) := by
      unfold lowerBarrierRaw
      fun_prop
    exact hraw.contDiffAt.congr_of_eventuallyEq
      (lowerBarrierPlateau_eventuallyEq_raw_of_gt hxgt)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The constant plateau is a frozen subsolution at ANY trap height `Q` with
`χ * Q ^ γ < 1`, provided the plateau value is capped by half the resulting
margin.  Generalizes `paperWaveOperator_const_subsolution_nonneg_pos_MChi`
(which is the case `Q = MChi p`, where the condition reads `χ < 1/2`). -/
theorem paperWaveOperator_const_subsolution_nonneg_pos_trap
    (p : CMParams) {c κ d Q : ℝ} {u : ℝ → ℝ}
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hα : p.α = p.m + p.γ - 1)
    (hQ0 : 0 < Q)
    (hQχ : p.χ * Q ^ p.γ < 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hdcap : (1 - p.χ) * d ≤ (1 - p.χ * Q ^ p.γ) / 2)
    (hu : InWaveTrapSet κ Q u) :
    ∀ x, 0 ≤ paperWaveOperator p c u (fun _ => d) x := by
  intro x
  rw [paperWaveOperator_const_eq p hu.cunif_bdd hu.nonneg x]
  apply mul_nonneg hd0.le
  have hden : 0 < 1 - p.χ := by linarith
  have hV0 : 0 ≤ frozenElliptic p u x :=
    frozenElliptic_nonneg_of_inWaveTrapSet p hu x
  have hVle : frozenElliptic p u x ≤ Q ^ p.γ :=
    frozenElliptic_le_rpow_of_inWaveTrapSet p hQ0 hu x
  have hdm1 : d ^ (p.m - 1) ≤ 1 :=
    Real.rpow_le_one hd0.le hd1 (sub_nonneg.mpr p.hm)
  have hdm10 : 0 ≤ d ^ (p.m - 1) :=
    Real.rpow_nonneg hd0.le _
  -- the chemotactic term is controlled by the trap height
  have hchem :
      p.χ * d ^ (p.m - 1) * frozenElliptic p u x ≤ p.χ * Q ^ p.γ := by
    calc
      p.χ * d ^ (p.m - 1) * frozenElliptic p u x ≤
          p.χ * 1 * (Q ^ p.γ) := by
        gcongr
      _ = p.χ * Q ^ p.γ := by ring
  -- the logistic term is controlled by the plateau cap
  have hdα : d ^ p.α ≤ d := by
    calc
      d ^ p.α ≤ d ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hd0 hd1 p.hα
      _ = d := Real.rpow_one d
  have hlogistic :
      (1 - p.χ) * d ^ p.α ≤ (1 - p.χ * Q ^ p.γ) / 2 :=
    (mul_le_mul_of_nonneg_left hdα hden.le).trans hdcap
  have hbudget :
      p.χ * Q ^ p.γ + (1 - p.χ * Q ^ p.γ) / 2 < 1 := by linarith
  have hpow : d ^ (p.m + p.γ - 1) = d ^ p.α := by rw [hα]
  rw [hpow]
  nlinarith [hchem, hlogistic, hbudget]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Error-tolerant paper-operator ledger with no sign assumption on `chi`.
Both algebraic cross-frozen terms are bounded by absolute Lipschitz costs. -/
theorem paperWaveOperator_diff_le_abs_of_approx_contact
    {p : CMParams} {c a M BV Ccross Ecross eta : ℝ}
    {u A W : ℝ → ℝ} {x₀ : ℝ}
    (ha : a = -p.χ) (hM : 0 ≤ M)
    (hAmem : A x₀ ∈ Set.Icc (0 : ℝ) M)
    (hWmem : W x₀ ∈ Set.Icc (0 : ℝ) M)
    (hWA : W x₀ ≤ A x₀)
    (hVnonneg : 0 ≤ frozenElliptic p u x₀)
    (hVbound : frozenElliptic p u x₀ ≤ BV)
    (hsecond : iteratedDeriv 2 A x₀ - iteratedDeriv 2 W x₀ ≤ eta)
    (hslope : |deriv A x₀ - deriv W x₀| ≤ eta)
    (hcross :
      a * p.m * (A x₀) ^ (p.m - 1) *
            deriv (frozenElliptic p u) x₀ * deriv A x₀
        - a * p.m * (W x₀) ^ (p.m - 1) *
            deriv (frozenElliptic p u) x₀ * deriv W x₀ ≤
      Ccross * (A x₀ - W x₀) + Ecross * eta) :
    paperWaveOperator p c u A x₀ - paperWaveOperator p c u W x₀ ≤
      (reactionLip p.α M + |a| * BV * rpowLip p.m M +
          |a| * rpowLip (p.m + p.γ) M + Ccross) *
          (A x₀ - W x₀)
        + (1 + |c| + Ecross) * eta := by
  have hgap : 0 ≤ A x₀ - W x₀ := sub_nonneg.mpr hWA
  have hV0 : 0 ≤ BV := le_trans hVnonneg hVbound
  have hVabs : |frozenElliptic p u x₀| ≤ BV := by
    rw [abs_of_nonneg hVnonneg]
    exact hVbound
  have hrxn :
      reactionFun p.α (A x₀) - reactionFun p.α (W x₀) ≤
        reactionLip p.α M * (A x₀ - W x₀) := by
    have habs := reaction_increment_abs_le p.hα hM hWmem hAmem
    have hle := le_abs_self
      (reactionFun p.α (A x₀) - reactionFun p.α (W x₀))
    rw [abs_of_nonneg hgap] at habs
    linarith
  have hpowm :
      (A x₀) ^ p.m - (W x₀) ^ p.m ≤
        rpowLip p.m M * (A x₀ - W x₀) :=
    rpow_increment_le_rpowLip p.hm hM hWmem hAmem hWA
  have hpowm0 : 0 ≤ (A x₀) ^ p.m - (W x₀) ^ p.m :=
    sub_nonneg.mpr
      (Real.rpow_le_rpow hWmem.1 hWA (le_trans zero_le_one p.hm))
  have hVterm :
      a * (A x₀) ^ p.m * frozenElliptic p u x₀ -
          a * (W x₀) ^ p.m * frozenElliptic p u x₀ ≤
        |a| * BV * rpowLip p.m M * (A x₀ - W x₀) := by
    calc
      a * (A x₀) ^ p.m * frozenElliptic p u x₀ -
          a * (W x₀) ^ p.m * frozenElliptic p u x₀ =
        a * ((A x₀) ^ p.m - (W x₀) ^ p.m) *
          frozenElliptic p u x₀ := by ring
      _ ≤ |a * ((A x₀) ^ p.m - (W x₀) ^ p.m) *
          frozenElliptic p u x₀| := le_abs_self _
      _ = |a| * ((A x₀) ^ p.m - (W x₀) ^ p.m) *
          |frozenElliptic p u x₀| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpowm0]
      _ ≤ |a| * (rpowLip p.m M * (A x₀ - W x₀)) * BV := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hpowm (abs_nonneg a)) hVabs
          (abs_nonneg _) (mul_nonneg (abs_nonneg a)
            (mul_nonneg (rpowLip_nonneg p.hm hM) hgap))
      _ = |a| * BV * rpowLip p.m M * (A x₀ - W x₀) := by ring
  have hmg : 1 ≤ p.m + p.γ := by linarith [p.hm, p.hγ]
  have hpowmg :
      (A x₀) ^ (p.m + p.γ) - (W x₀) ^ (p.m + p.γ) ≤
        rpowLip (p.m + p.γ) M * (A x₀ - W x₀) :=
    rpow_increment_le_rpowLip hmg hM hWmem hAmem hWA
  have hpowmg0 : 0 ≤
      (A x₀) ^ (p.m + p.γ) - (W x₀) ^ (p.m + p.γ) :=
    sub_nonneg.mpr
      (Real.rpow_le_rpow hWmem.1 hWA (le_trans zero_le_one hmg))
  have hdiag :
      -a * (A x₀) ^ (p.m + p.γ) -
          (-a * (W x₀) ^ (p.m + p.γ)) ≤
        |a| * rpowLip (p.m + p.γ) M * (A x₀ - W x₀) := by
    calc
      -a * (A x₀) ^ (p.m + p.γ) -
          (-a * (W x₀) ^ (p.m + p.γ)) =
        -a * ((A x₀) ^ (p.m + p.γ) -
          (W x₀) ^ (p.m + p.γ)) := by ring
      _ ≤ |-a * ((A x₀) ^ (p.m + p.γ) -
          (W x₀) ^ (p.m + p.γ))| := le_abs_self _
      _ = |a| * ((A x₀) ^ (p.m + p.γ) -
          (W x₀) ^ (p.m + p.γ)) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hpowmg0]
      _ ≤ |a| * (rpowLip (p.m + p.γ) M * (A x₀ - W x₀)) :=
        mul_le_mul_of_nonneg_left hpowmg (abs_nonneg a)
      _ = |a| * rpowLip (p.m + p.γ) M * (A x₀ - W x₀) := by ring
  have hcSlope :
      c * deriv A x₀ - c * deriv W x₀ ≤ |c| * eta := by
    calc
      c * deriv A x₀ - c * deriv W x₀ =
          c * (deriv A x₀ - deriv W x₀) := by ring
      _ ≤ |c * (deriv A x₀ - deriv W x₀)| := le_abs_self _
      _ = |c| * |deriv A x₀ - deriv W x₀| := abs_mul _ _
      _ ≤ |c| * eta :=
        mul_le_mul_of_nonneg_left hslope (abs_nonneg c)
  rw [paperWaveOperator_eq_derivative_expansion p ha hAmem.1,
    paperWaveOperator_eq_derivative_expansion p ha hWmem.1]
  nlinarith [hrxn, hVterm, hdiag, hcSlope, hsecond, hcross]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Cross-frozen gradient increment controlled by the logarithmic slope of
the upper contact profile.  No sign of the frozen resolver gradient is used.

The power difference is split around `deriv A`; this is the form needed when
`A` is the stationary lower plateau and `W` is an arbitrary Cauchy slice. -/
theorem paperCrossGradient_diff_le_of_upper_barrier_log_slope_abs
    {p : CMParams} {a M BVd K eta : ℝ}
    {u A W : ℝ → ℝ} {x₀ : ℝ}
    (hM : 0 < M) (hBVd : 0 ≤ BVd) (hK : 0 ≤ K)
    (hW0 : 0 ≤ W x₀) (hWA : W x₀ ≤ A x₀) (hAM : A x₀ ≤ M)
    (hVpabs : |deriv (frozenElliptic p u) x₀| ≤ BVd)
    (hAderiv : |deriv A x₀| ≤ K * A x₀)
    (hslope : |deriv A x₀ - deriv W x₀| ≤ eta) :
    a * p.m * (A x₀) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x₀ * deriv A x₀
      - a * p.m * (W x₀) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x₀ * deriv W x₀ ≤
      (|a| * p.m * BVd * K * p.m * M ^ (p.m - 1)) *
          (A x₀ - W x₀)
        + (|a| * p.m * BVd * M ^ (p.m - 1)) * eta := by
  let r : ℝ := p.m - 1
  let ds : ℝ := deriv A x₀ - deriv W x₀
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  have hr0 : 0 ≤ r := by
    dsimp [r]
    linarith [p.hm]
  have hA0 : 0 ≤ A x₀ := le_trans hW0 hWA
  have hgap : 0 ≤ A x₀ - W x₀ := sub_nonneg.mpr hWA
  have hWr0 : 0 ≤ (W x₀) ^ r := Real.rpow_nonneg hW0 r
  have hpowdiff0 : 0 ≤ (A x₀) ^ r - (W x₀) ^ r :=
    sub_nonneg.mpr (Real.rpow_le_rpow hW0 hWA hr0)
  have hArM : (A x₀) ^ r ≤ M ^ r :=
    Real.rpow_le_rpow hA0 hAM hr0
  have hWrM : (W x₀) ^ r ≤ M ^ r :=
    (Real.rpow_le_rpow hW0 hWA hr0).trans hArM
  have hweighted :
      A x₀ * ((A x₀) ^ r - (W x₀) ^ r) ≤
        (r + 1) * M ^ r * (A x₀ - W x₀) :=
    upper_weighted_rpow_increment_le hr0 hM hW0 hWA hAM
  have hds : |ds| ≤ eta := by
    simpa [ds] using hslope
  have hKabs :
      |a * p.m * deriv (frozenElliptic p u) x₀| ≤
        |a| * p.m * BVd := by
    rw [abs_mul, abs_mul, abs_of_nonneg hm0]
    exact mul_le_mul_of_nonneg_left hVpabs
      (mul_nonneg (abs_nonneg a) hm0)
  have hsplit :
      (A x₀) ^ r * deriv A x₀ - (W x₀) ^ r * deriv W x₀ =
        ((A x₀) ^ r - (W x₀) ^ r) * deriv A x₀ +
          (W x₀) ^ r * ds := by
    dsimp [ds]
    ring
  have hterm1 :
      |((A x₀) ^ r - (W x₀) ^ r) * deriv A x₀| ≤
        K * (r + 1) * M ^ r * (A x₀ - W x₀) := by
    rw [abs_mul, abs_of_nonneg hpowdiff0]
    calc
      ((A x₀) ^ r - (W x₀) ^ r) * |deriv A x₀| ≤
          ((A x₀) ^ r - (W x₀) ^ r) * (K * A x₀) :=
        mul_le_mul_of_nonneg_left hAderiv hpowdiff0
      _ = K * (A x₀ * ((A x₀) ^ r - (W x₀) ^ r)) := by ring
      _ ≤ K * ((r + 1) * M ^ r * (A x₀ - W x₀)) :=
        mul_le_mul_of_nonneg_left hweighted hK
      _ = K * (r + 1) * M ^ r * (A x₀ - W x₀) := by ring
  have hterm2 : |(W x₀) ^ r * ds| ≤ M ^ r * eta := by
    rw [abs_mul, abs_of_nonneg hWr0]
    exact mul_le_mul hWrM hds (abs_nonneg ds)
      (Real.rpow_nonneg hM.le r)
  have hbracket :
      |(A x₀) ^ r * deriv A x₀ - (W x₀) ^ r * deriv W x₀| ≤
        K * (r + 1) * M ^ r * (A x₀ - W x₀) + M ^ r * eta := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  calc
    a * p.m * (A x₀) ^ r * deriv (frozenElliptic p u) x₀ * deriv A x₀
        - a * p.m * (W x₀) ^ r * deriv (frozenElliptic p u) x₀ * deriv W x₀ =
      (a * p.m * deriv (frozenElliptic p u) x₀) *
        ((A x₀) ^ r * deriv A x₀ - (W x₀) ^ r * deriv W x₀) := by
          ring
    _ ≤ |(a * p.m * deriv (frozenElliptic p u) x₀) *
        ((A x₀) ^ r * deriv A x₀ - (W x₀) ^ r * deriv W x₀)| :=
      le_abs_self _
    _ = |a * p.m * deriv (frozenElliptic p u) x₀| *
        |(A x₀) ^ r * deriv A x₀ - (W x₀) ^ r * deriv W x₀| :=
      abs_mul _ _
    _ ≤ (|a| * p.m * BVd) *
        (K * (r + 1) * M ^ r * (A x₀ - W x₀) + M ^ r * eta) :=
      mul_le_mul hKabs hbracket (abs_nonneg _)
        (mul_nonneg (mul_nonneg (abs_nonneg a) hm0) hBVd)
    _ = (|a| * p.m * BVd * K * p.m * M ^ (p.m - 1)) *
          (A x₀ - W x₀)
        + (|a| * p.m * BVd * M ^ (p.m - 1)) * eta := by
      dsimp [r]
      ring
/-- The complete paper-operator estimate at an approximate upper contact.
The frozen resolver value and gradient bounds are generated internally from
the global strip `0 ≤ q ≤ Q`; no monotonicity or wave-trap property of `q` is
assumed. -/
theorem paperWaveOperator_diff_le_of_upper_barrier_contact_abs
    (p : CMParams) {c Q M K eta : ℝ}
    {q A W : ℝ → ℝ} {x₀ : ℝ}
    (hQ : 0 ≤ Q) (hM : 0 < M) (hK : 0 ≤ K)
    (hq : IsCUnifBdd q) (hqQ : ∀ x, q x ∈ Set.Icc (0 : ℝ) Q)
    (hAmem : A x₀ ∈ Set.Icc (0 : ℝ) M)
    (hWmem : W x₀ ∈ Set.Icc (0 : ℝ) M)
    (hWA : W x₀ ≤ A x₀)
    (hAderiv : |deriv A x₀| ≤ K * A x₀)
    (hsecond : iteratedDeriv 2 A x₀ - iteratedDeriv 2 W x₀ ≤ eta)
    (hslope : |deriv A x₀ - deriv W x₀| ≤ eta) :
    paperWaveOperator p c q A x₀ - paperWaveOperator p c q W x₀ ≤
      (reactionLip p.α M + |p.χ| * (Q ^ p.γ) * rpowLip p.m M +
          |p.χ| * rpowLip (p.m + p.γ) M +
          |p.χ| * p.m * (Q ^ p.γ) * K * p.m * M ^ (p.m - 1)) *
          (A x₀ - W x₀)
        + (1 + |c| +
          |p.χ| * p.m * (Q ^ p.γ) * M ^ (p.m - 1)) * eta := by
  let Ccross : ℝ :=
    |p.χ| * p.m * (Q ^ p.γ) * K * p.m * M ^ (p.m - 1)
  let Ecross : ℝ :=
    |p.χ| * p.m * (Q ^ p.γ) * M ^ (p.m - 1)
  have hVnonneg : 0 ≤ frozenElliptic p q x₀ :=
    frozenElliptic_nonneg p (fun y => (hqQ y).1) x₀
  have hVbound : frozenElliptic p q x₀ ≤ Q ^ p.γ := by
    apply frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hQ p.γ)
      hq.1 (fun y => (hqQ y).1)
    intro y
    exact Real.rpow_le_rpow (hqQ y).1 (hqQ y).2
      (zero_le_one.trans p.hγ)
  have hVderiv : |deriv (frozenElliptic p q) x₀| ≤ Q ^ p.γ :=
    frozenElliptic_deriv_abs_le_rpow_of_Icc p hQ hq hqQ x₀
  have hcross :
      (-p.χ) * p.m * (A x₀) ^ (p.m - 1) *
            deriv (frozenElliptic p q) x₀ * deriv A x₀
        - (-p.χ) * p.m * (W x₀) ^ (p.m - 1) *
            deriv (frozenElliptic p q) x₀ * deriv W x₀ ≤
      Ccross * (A x₀ - W x₀) + Ecross * eta := by
    simpa [Ccross, Ecross, abs_neg] using
      paperCrossGradient_diff_le_of_upper_barrier_log_slope_abs
        (p := p) (a := -p.χ) (M := M) (BVd := Q ^ p.γ)
        (K := K) (eta := eta) (u := q) (A := A) (W := W) (x₀ := x₀)
        hM (Real.rpow_nonneg hQ p.γ) hK hWmem.1 hWA hAmem.2
        hVderiv hAderiv hslope
  have hop := paperWaveOperator_diff_le_abs_of_approx_contact
    (p := p) (c := c) (a := -p.χ) (M := M) (BV := Q ^ p.γ)
    (Ccross := Ccross) (Ecross := Ecross) (eta := eta)
    (u := q) (A := A) (W := W) (x₀ := x₀)
    rfl hM.le hAmem hWmem hWA hVnonneg hVbound hsecond hslope hcross
  simpa [Ccross, Ecross, abs_neg] using hop
/-- Away from its unique `C¹` splice, the patched lower barrier has a
uniform logarithmic-slope bound on both branches.  The constant branch is
trivial; the decreasing branch uses the raw two-exponential estimate. -/
theorem lowerBarrierPlateau_deriv_abs_le_mul_away
    {kappa kappaTilde D x : ℝ}
    (hkappa : 0 < kappa) (hgap : 0 < kappaTilde - kappa)
    (hD : 0 < D) (hx : x ≠ lowerBarrierXPlus kappa kappaTilde D) :
    |deriv (lowerBarrierPlateau kappa kappaTilde D) x| ≤
      kappaTilde * lowerBarrierPlateau kappa kappaTilde D x := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · have heq := lowerBarrierPlateau_eventuallyEq_const_of_lt hxlt
    rw [heq.deriv_eq]
    simp only [deriv_const, abs_zero]
    exact mul_nonneg (by linarith)
      (lowerBarrierPlateau_pos hkappa hgap hD x).le
  · have heq := lowerBarrierPlateau_eventuallyEq_raw_of_gt hxgt
    rw [heq.deriv_eq, lowerBarrierPlateau_eq_raw_of_xplus_lt hxgt]
    exact lowerBarrierRaw_deriv_abs_le_mul_of_xplus_le
      hkappa hgap hD hxgt.le
/-- Approximate-contact operator bound for the patched plateau away from its
splice.  The current slice needs only the global strip `0 ≤ q ≤ Q`; in
particular it need not lie in a wave trap. -/
theorem paperWaveOperator_lowerBarrierPlateau_diff_le_of_approx_contact_abs
    (p : CMParams) {c Q M kappa kappaTilde D eta x : ℝ}
    {q : ℝ → ℝ}
    (hQ : 0 ≤ Q) (hM : 0 < M)
    (hq : IsCUnifBdd q) (hqQ : ∀ y, q y ∈ Set.Icc (0 : ℝ) Q)
    (hkappa : 0 < kappa) (hgap : 0 < kappaTilde - kappa)
    (hD : 0 < D)
    (hx : x ≠ lowerBarrierXPlus kappa kappaTilde D)
    (hAM : lowerBarrierPlateau kappa kappaTilde D x ≤ M)
    (hcontact : q x ≤ lowerBarrierPlateau kappa kappaTilde D x)
    (hsecond :
      iteratedDeriv 2 (lowerBarrierPlateau kappa kappaTilde D) x -
        iteratedDeriv 2 q x ≤ eta)
    (hslope :
      |deriv (lowerBarrierPlateau kappa kappaTilde D) x - deriv q x| ≤ eta) :
    paperWaveOperator p c q (lowerBarrierPlateau kappa kappaTilde D) x -
        paperWaveOperator p c q q x ≤
      (reactionLip p.α M + |p.χ| * (Q ^ p.γ) * rpowLip p.m M +
          |p.χ| * rpowLip (p.m + p.γ) M +
          |p.χ| * p.m * (Q ^ p.γ) * kappaTilde * p.m *
            M ^ (p.m - 1)) *
          (lowerBarrierPlateau kappa kappaTilde D x - q x)
        + (1 + |c| +
          |p.χ| * p.m * (Q ^ p.γ) * M ^ (p.m - 1)) * eta := by
  have hA0 : 0 ≤ lowerBarrierPlateau kappa kappaTilde D x :=
    (lowerBarrierPlateau_pos hkappa hgap hD x).le
  have hqM : q x ∈ Set.Icc (0 : ℝ) M :=
    ⟨(hqQ x).1, hcontact.trans hAM⟩
  exact paperWaveOperator_diff_le_of_upper_barrier_contact_abs
    p hQ hM (by linarith : 0 ≤ kappaTilde) hq hqQ
    ⟨hA0, hAM⟩ hqM hcontact
    (lowerBarrierPlateau_deriv_abs_le_mul_away hkappa hgap hD hx)
    hsecond hslope
/-- Splice-side version using the constant profile with the plateau value.
Both first derivatives vanish at contact, so the cross-gradient gap cost is
zero and only its universal `eta` cost remains. -/
theorem paperWaveOperator_const_diff_le_of_approx_contact_abs
    (p : CMParams) {c Q M d eta x : ℝ}
    {q : ℝ → ℝ}
    (hQ : 0 ≤ Q) (hM : 0 < M) (heta : 0 ≤ eta)
    (hq : IsCUnifBdd q) (hqQ : ∀ y, q y ∈ Set.Icc (0 : ℝ) Q)
    (hd : d ∈ Set.Icc (0 : ℝ) M) (hcontact : q x ≤ d)
    (hqx : deriv q x = 0)
    (hsecond : -iteratedDeriv 2 q x ≤ eta) :
    paperWaveOperator p c q (fun _ : ℝ => d) x -
        paperWaveOperator p c q q x ≤
      (reactionLip p.α M + |p.χ| * (Q ^ p.γ) * rpowLip p.m M +
          |p.χ| * rpowLip (p.m + p.γ) M) * (d - q x)
        + (1 + |c| +
          |p.χ| * p.m * (Q ^ p.γ) * M ^ (p.m - 1)) * eta := by
  have hqM : q x ∈ Set.Icc (0 : ℝ) M :=
    ⟨(hqQ x).1, hcontact.trans hd.2⟩
  have hAderiv : |deriv (fun _ : ℝ => d) x| ≤ 0 * d := by simp
  have hslope : |deriv (fun _ : ℝ => d) x - deriv q x| ≤ eta := by
    simp [hqx, heta]
  have hsecond' :
      iteratedDeriv 2 (fun _ : ℝ => d) x - iteratedDeriv 2 q x ≤ eta := by
    simpa only [iteratedDeriv_const, show (2 : ℕ) ≠ 0 by norm_num,
      ite_false, zero_sub] using hsecond
  have hop := paperWaveOperator_diff_le_of_upper_barrier_contact_abs
    p (c := c) (Q := Q) (M := M) (K := 0) (eta := eta)
    (q := q) (A := fun _ : ℝ => d) (W := q) (x₀ := x)
    hQ hM (show 0 ≤ (0 : ℝ) by norm_num) hq hqQ hd hqM
    hcontact hAderiv hsecond' hslope
  simpa using hop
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
open Filter Function MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosTrapPlateauFloor_le_one (p : CMParams) (Q : ℝ) :
    chiPosTrapPlateauFloor p Q ≤ 1 :=
  min_le_left _ _
theorem chiPosTrapPlateauFloor_cap
    (p : CMParams) {Q d : ℝ} (hχ1 : p.χ < 1)
    (hd : d ≤ chiPosTrapPlateauFloor p Q) :
    (1 - p.χ) * d ≤ (1 - p.χ * Q ^ p.γ) / 2 := by
  have hden : 0 < 1 - p.χ := by linarith
  have hfrac :
      d ≤ (1 - p.χ * Q ^ p.γ) / (2 * (1 - p.χ)) :=
    hd.trans (min_le_right _ _)
  calc
    (1 - p.χ) * d ≤
        (1 - p.χ) *
          ((1 - p.χ * Q ^ p.γ) / (2 * (1 - p.χ))) :=
      mul_le_mul_of_nonneg_left hfrac hden.le
    _ = (1 - p.χ * Q ^ p.γ) / 2 := by
      field_simp [ne_of_gt hden]
theorem scaledUpperBarrier_add_log_div_eq_upperBarrier
    {kappa Q : ℝ} (hkappa : 0 < kappa) (hQ : 0 < Q) (x : ℝ) :
    scaledUpperBarrier kappa Q (x + Real.log Q / kappa) =
      upperBarrier kappa Q x := by
  unfold scaledUpperBarrier upperBarrier
  congr 1
  have harg :
      -kappa * (x + Real.log Q / kappa) =
        -kappa * x - Real.log Q := by
    field_simp [ne_of_gt hkappa]
    ring
  rw [harg, Real.exp_sub, Real.exp_log hQ]
  field_simp [ne_of_gt hQ]
/-- Translation covariance with independently translated frozen profile and
test profile. -/
theorem paperWaveOperator_comp_add_const
    (p : CMParams) {c : ℝ} {u W : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu0 : ∀ x, 0 ≤ u x) (a x : ℝ) :
    paperWaveOperator p c (fun y => u (y + a)) (fun y => W (y + a)) x =
      paperWaveOperator p c u W (x + a) := by
  unfold paperWaveOperator
  simp only
  rw [congrFun (iteratedDeriv_comp_add_const 2 W a) x,
    deriv_comp_add_const W a x,
    frozenElliptic_comp_add_const p hu hu0 a x,
    frozenElliptic_deriv_comp_add_const p hu hu0 a x]
theorem InTimeWaveTrapSet.shifted_slice_inWaveTrapSet
    {kappa Q T t : ℝ} {q : ℝ → ℝ → ℝ}
    (hkappa : 0 < kappa) (hQ : 0 < Q)
    (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    InWaveTrapSet kappa Q
      (fun x => q t (x + Real.log Q / kappa)) := by
  constructor
  · exact isCUnifBdd_comp_add_const (htrap.slice_cunif ht)
      (Real.log Q / kappa)
  · intro x
    constructor
    · exact htrap.nonneg ht _
    · calc
        q t (x + Real.log Q / kappa) ≤
            scaledUpperBarrier kappa Q
              (x + Real.log Q / kappa) := htrap.le_scaledUpperBarrier ht _
        _ = upperBarrier kappa Q x :=
          scaledUpperBarrier_add_log_div_eq_upperBarrier hkappa hQ x
/-- The general-height constant ledger on a scaled trap slice.  Its proof
uses `paperWaveOperator_const_subsolution_nonneg_pos_trap` at height `Q`. -/
theorem paperWaveOperator_const_subsolution_nonneg_pos_scaled
    (p : CMParams) {Q T c kappa d t : ℝ}
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hα : p.α = p.m + p.γ - 1)
    (hkappa : 0 < kappa) (hQ : 0 < Q)
    (hQχ : p.χ * Q ^ p.γ < 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hdcap : (1 - p.χ) * d ≤ (1 - p.χ * Q ^ p.γ) / 2)
    {q : ℝ → ℝ → ℝ} (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ x, 0 ≤ paperWaveOperator p c (q t) (fun _ => d) x := by
  let a : ℝ := Real.log Q / kappa
  let qshift : ℝ → ℝ := fun y => q t (y + a)
  have hshift : InWaveTrapSet kappa Q qshift := by
    simpa only [qshift, a] using
      htrap.shifted_slice_inWaveTrapSet hkappa hQ ht
  have hconst := paperWaveOperator_const_subsolution_nonneg_pos_trap
    p (c := c) hχ0 hχ1 hα hQ hQχ hd0 hd1 hdcap hshift
  intro x
  have hs := hconst (x - a)
  have hcov := paperWaveOperator_comp_add_const p
    (c := c) (u := q t) (W := fun _ : ℝ => d)
    (htrap.slice_cunif ht) (fun y => htrap.nonneg ht y) a (x - a)
  rw [hcov] at hs
  simpa only [sub_add_cancel] using hs
theorem paperWaveOperator_lowerBarrierPlateau_nonneg_chiPos_scaled_away
    (p : CMParams) {Q T c kappa kappaTilde D t x : ℝ}
    (hcond : PositivePaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q) (hQχ : p.χ * Q ^ p.γ < 1)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ y, lowerBarrierPlateau kappa kappaTilde D y ≤
      chiPosTrapPlateauFloor p Q)
    {q : ℝ → ℝ → ℝ} (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hx : x ≠ lowerBarrierXPlus kappa kappaTilde D) :
    0 ≤ paperWaveOperator p c (q t)
      (lowerBarrierPlateau kappa kappaTilde D) x := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · let d := lowerBarrierRaw kappa kappaTilde D
        (lowerBarrierXPlus kappa kappaTilde D)
    have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
    have hd0 : 0 < d := by
      dsimp [d]
      exact lowerBarrierRaw_pos_at_xplus hcond.hκ0
        (sub_pos.mpr hcond.hgap) hDpos
    have hd : d ≤ chiPosTrapPlateauFloor p Q := by
      simpa [d, lowerBarrierPlateau_eq_const_of_le
        (le_refl (lowerBarrierXPlus kappa kappaTilde D))] using
          hplateau (lowerBarrierXPlus kappa kappaTilde D)
    have hχ1 : p.χ < 1 := by linarith [hcond.chi_lt_half]
    have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
    have hconst := paperWaveOperator_const_subsolution_nonneg_pos_scaled
      p (c := c) hcond.hχ_nonneg hχ1 hcond.hα_eq hcond.hκ0 hQpos hQχ hd0
        (hd.trans (chiPosTrapPlateauFloor_le_one p Q))
        (chiPosTrapPlateauFloor_cap p hχ1 hd) htrap ht x
    have heq := lowerBarrierPlateau_eventuallyEq_const_of_lt hxlt
    have hval :
        lowerBarrierPlateau kappa kappaTilde D x = d := by
      rw [lowerBarrierPlateau_eq_const_of_le hxlt.le]
    have hderiv :
        deriv (lowerBarrierPlateau kappa kappaTilde D) x = 0 := by
      rw [heq.deriv_eq]
      simp
    have hderiv2 :
        iteratedDeriv 2 (lowerBarrierPlateau kappa kappaTilde D) x = 0 := by
      rw [heq.iteratedDeriv_eq 2]
      simp only [iteratedDeriv_const, show (2 : ℕ) ≠ 0 from by norm_num,
        ite_false]
    have hconst2 : iteratedDeriv 2 (fun _ : ℝ => d) x = 0 := by
      simp only [iteratedDeriv_const, show (2 : ℕ) ≠ 0 from by norm_num,
        ite_false]
    have hopEq :
        paperWaveOperator p c (q t)
            (lowerBarrierPlateau kappa kappaTilde D) x =
          paperWaveOperator p c (q t) (fun _ => d) x := by
      unfold paperWaveOperator
      dsimp only
      rw [hval, hderiv, hderiv2, hconst2]
      simp
    rw [hopEq]
    exact hconst
  · have hregion :
        x ∈ Set.Ioi (lowerBarrierXMinus kappa kappaTilde D) := by
      exact lt_trans
        (lowerBarrierXMinus_lt_xplus hcond.hκ0
          (sub_pos.mpr hcond.hgap) (lt_of_lt_of_le zero_lt_one hD1)) hxgt
    have hraw := paperWaveOperator_lowerBarrierRaw_nonneg_chiPos_scaled
      p hcond hQ hD hD1 htrap ht hregion
    have heq := lowerBarrierPlateau_eventuallyEq_raw_of_gt hxgt
    have hval : lowerBarrierPlateau kappa kappaTilde D x =
        lowerBarrierRaw kappa kappaTilde D x :=
      lowerBarrierPlateau_eq_raw_of_xplus_lt hxgt
    have hderiv : deriv (lowerBarrierPlateau kappa kappaTilde D) x =
        deriv (lowerBarrierRaw kappa kappaTilde D) x := heq.deriv_eq
    have hderiv2 :
        iteratedDeriv 2 (lowerBarrierPlateau kappa kappaTilde D) x =
          iteratedDeriv 2 (lowerBarrierRaw kappa kappaTilde D) x :=
      heq.iteratedDeriv_eq 2
    unfold paperWaveOperator at hraw ⊢
    dsimp only
    rw [hval, hderiv, hderiv2]
    exact hraw
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) (hceiling : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {c t₀ T kappa kappaTilde D Q : ℝ}
    (ht₀ : 0 < t₀) (hT : 0 < T)
    (hcond : PositivePaperLemma42ExactConditions
      p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q) (hQχ : p.χ * Q ^ p.γ < 1)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      chiPosTrapPlateauFloor p Q)
    (htrap : InTimeWaveTrapSet kappa Q T (fun t x =>
      wholeLineCauchyGlobalU p u₀ (t₀ + t)
        (x + c * (t₀ + t))))
    (hinit : ∀ x, lowerBarrierPlateau kappa kappaTilde D x ≤
      wholeLineCauchyGlobalU p u₀ t₀ (x + c * t₀)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      lowerBarrierPlateau kappa kappaTilde D x ≤
        wholeLineCauchyGlobalU p u₀ (t₀ + t)
          (x + c * (t₀ + t)) := by
  let A : ℝ → ℝ := lowerBarrierPlateau kappa kappaTilde D
  let w : ℝ → ℝ → ℝ := fun t x =>
    wholeLineCauchyGlobalU p u₀ (t₀ + t)
      (x + c * (t₀ + t))
  let tau : ℝ → ℝ := fun t => max t 0
  let we : ℝ → ℝ → ℝ := fun t x => w (tau t) x
  let C0 : ℝ :=
    reactionLip p.α Q + |p.χ| * (Q ^ p.γ) * rpowLip p.m Q +
      |p.χ| * rpowLip (p.m + p.γ) Q
  let C : ℝ := C0 +
    |p.χ| * p.m * (Q ^ p.γ) * kappaTilde * p.m *
      Q ^ (p.m - 1)
  let E : ℝ := 1 + |c| +
    |p.χ| * p.m * (Q ^ p.γ) * Q ^ (p.m - 1)
  let X : ℝ := lowerBarrierXPlus kappa kappaTilde D
  have hQ0 : 0 ≤ Q := le_trans zero_le_one hQ
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hgap : 0 < kappaTilde - kappa := sub_pos.mpr hcond.hgap
  have hkappaTilde0 : 0 ≤ kappaTilde := by
    linarith [hcond.hκ0, hcond.hgap]
  have hmg : 1 ≤ p.m + p.γ := by
    linarith [p.hm, p.hγ]
  have hC0_nonneg : 0 ≤ C0 := by
    dsimp only [C0]
    have hreact : 0 ≤ reactionLip p.α Q :=
      reactionLip_nonneg p.hα hQ0
    have hLm : 0 ≤ rpowLip p.m Q := rpowLip_nonneg p.hm hQ0
    have hLmg : 0 ≤ rpowLip (p.m + p.γ) Q :=
      rpowLip_nonneg hmg hQ0
    positivity
  have hcross_nonneg :
      0 ≤ |p.χ| * p.m * (Q ^ p.γ) * kappaTilde * p.m *
        Q ^ (p.m - 1) := by
    have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
    positivity
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg hC0_nonneg hcross_nonneg
  have hE_nonneg : 0 ≤ E := by
    dsimp only [E]
    have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
    positivity
  have hA_mem : ∀ x, A x ∈ Set.Icc (0 : ℝ) Q := by
    intro x
    constructor
    · exact (lowerBarrierPlateau_pos hcond.hκ0 hgap hDpos x).le
    · exact (hplateau x).trans
        ((chiPosTrapPlateauFloor_le_one p Q).trans hQ)
  have htau_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → tau t = t := by
    intro t ht
    exact max_eq_left ht.1
  have hwe_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → we t = w t := by
    intro t ht
    funext x
    simp only [we, htau_eq ht]
  have hwe_cont : Continuous (fun q : ℝ × ℝ => we q.1 q.2) := by
    rw [continuous_iff_continuousAt]
    intro q
    have hphys : 0 < t₀ + tau q.1 := by
      have htau0 : 0 ≤ tau q.1 := by
        dsimp only [tau]
        exact le_max_right _ _
      linarith
    have hjoint := wholeLineCauchyGlobalU_joint_hasFDerivAt_positive
      p hceiling u₀ hu₀ hphys
        (x := q.2 + c * (t₀ + tau q.1))
    have hmap : ContinuousAt
        (fun r : ℝ × ℝ =>
          (t₀ + tau r.1, r.2 + c * (t₀ + tau r.1))) q := by
      dsimp only [tau]
      fun_prop
    simpa [we, w, Function.comp_def] using
      hjoint.continuousAt.comp
        (f := fun r : ℝ × ℝ =>
          (t₀ + tau r.1, r.2 + c * (t₀ + tau r.1))) hmap
  have hdiff_cont : Continuous (fun q : ℝ × ℝ =>
      A q.2 - we q.1 q.2) := by
    exact ((lowerBarrierPlateau_continuous
      kappa kappaTilde D).comp continuous_snd).sub hwe_cont
  have htimeOp : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => we s x)
        (paperWaveOperator p c (we t) (we t) x) t := by
    intro t x ht
    have hphys : 0 < t₀ + t := by linarith [ht₀, ht.1]
    have hraw :=
      wholeLineCauchyGlobal_coMovingRestart_hasDerivAt_paperWaveOperator
        p hceiling u₀ hu₀ c t₀ hphys x
    have hev : (fun s : ℝ => we s x) =ᶠ[𝓝 t]
        fun s => w s x := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      change 0 < s at hs
      simp only [we, tau, max_eq_left hs.le]
    have hcongr := hraw.congr_of_eventuallyEq hev
    rw [hwe_eq ⟨ht.1.le, ht.2⟩]
    simpa only [w] using hcongr
  have hspace : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      ContDiff ℝ 2 (we t) := by
    intro t ht
    have hphys : 0 < t₀ + t := by linarith [ht₀, ht.1]
    rw [hwe_eq ⟨ht.1.le, ht.2⟩]
    exact wholeLineCauchyGlobal_coMovingRestart_contDiff_two
      p hceiling u₀ hu₀ c t₀ hphys
  have hcomparison :=
    stationary_C1splice_le_of_approx_contact_parabolic_comparison
      (T := T) (B := Q) (C := C) (E := E) (X := X)
      (A := A) (u := we) hT hC_nonneg hE_nonneg
      (by
        intro x hx
        dsimp only [A, X]
        rw [lowerBarrierPlateau_eq_const_of_le hx,
          lowerBarrierPlateau_eq_const_of_le le_rfl])
      (by
        dsimp only [A, X]
        exact lowerBarrierPlateau_hasDerivAt_xplus
          hcond.hκ0 hgap hDpos)
      (by
        intro x hx
        exact lowerBarrierPlateau_contDiffAt_two_of_ne_xplus hx)
      hdiff_cont
      (by
        intro t ht x
        rw [hwe_eq ht, abs_le]
        have hwt0 : 0 ≤ w t x := htrap.nonneg ht x
        have hwtQ : w t x ≤ Q := htrap.le_M ht x
        have hAx := hA_mem x
        constructor
        · linarith [hAx.1, hwtQ]
        · linarith [hAx.2, hwt0])
      (by
        intro x
        rw [hwe_eq (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) T from
          ⟨le_rfl, hT.le⟩)]
        simpa only [A, w, zero_add, add_zero] using hinit x)
      hspace
      (by
        intro t x ht
        exact ((hasDerivAt_const t (A x)).sub
          (htimeOp ht)).differentiableAt.hasDerivAt)
      (by
        intro eta heta t x ht hx hcontact hslopeRaw hsecondRaw
        have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
        have hslice : we t = w t := hwe_eq htIcc
        have hqC : IsCUnifBdd (we t) := by
          rw [hslice]
          exact htrap.slice_cunif htIcc
        have hqQ : ∀ y, we t y ∈ Set.Icc (0 : ℝ) Q := by
          intro y
          rw [hslice]
          exact ⟨htrap.nonneg htIcc y, htrap.le_M htIcc y⟩
        have hcontact' : we t x ≤ A x := by linarith
        have hA2 : ContDiffAt ℝ 2 A x :=
          lowerBarrierPlateau_contDiffAt_two_of_ne_xplus hx
        have hwe2 : ContDiff ℝ 2 (we t) := hspace ht
        have hslope : |deriv A x - deriv (we t) x| ≤ eta := by
          have heq : deriv (fun y => A y - we t y) x =
              deriv A x - deriv (we t) x :=
            deriv_sub (hA2.differentiableAt (by norm_num))
              (hwe2.differentiable (by norm_num) x)
          rw [heq] at hslopeRaw
          exact hslopeRaw.le
        have hsecond : iteratedDeriv 2 A x -
            iteratedDeriv 2 (we t) x ≤ eta := by
          have heq : deriv (deriv (fun y => A y - we t y)) x =
              iteratedDeriv 2 A x - iteratedDeriv 2 (we t) x := by
            calc
              deriv (deriv (fun y => A y - we t y)) x =
                  iteratedDeriv 2 (fun y => A y - we t y) x := by
                simp [iteratedDeriv_succ, iteratedDeriv_zero]
              _ = iteratedDeriv 2 A x - iteratedDeriv 2 (we t) x :=
                iteratedDeriv_fun_sub hA2 hwe2.contDiffAt
          rw [heq] at hsecondRaw
          exact hsecondRaw.le
        have hop :=
          paperWaveOperator_lowerBarrierPlateau_diff_le_of_approx_contact_abs
            p (c := c) (Q := Q) (M := Q) (kappa := kappa)
            (kappaTilde := kappaTilde) (D := D) (eta := eta)
            (x := x) (q := we t) hQ0 hQpos hqC hqQ hcond.hκ0
            hgap hDpos hx (hA_mem x).2 hcontact' hsecond hslope
        have hsubActual :=
          paperWaveOperator_lowerBarrierPlateau_nonneg_chiPos_scaled_away
            p hcond hQ hQχ hD hD1 hplateau htrap htIcc hx
        have hsub : 0 ≤ paperWaveOperator p c (we t) A x := by
          simpa only [A, hslice] using hsubActual
        have hop' : paperWaveOperator p c (we t) A x -
              paperWaveOperator p c (we t) (we t) x ≤
            C * (A x - we t x) + E * eta := by
          simpa only [A, C, C0, E] using hop
        have htimeDeriv := (hasDerivAt_const t (A x)).sub
          (htimeOp (t := t) (x := x) ht)
        have htimeEq : deriv (fun s : ℝ => A x - we s x) t =
            -paperWaveOperator p c (we t) (we t) x := by
          calc
            deriv (fun s : ℝ => A x - we s x) t =
                0 - paperWaveOperator p c (we t) (we t) x :=
              htimeDeriv.deriv
            _ = -paperWaveOperator p c (we t) (we t) x := zero_sub _
        rw [htimeEq]
        linarith [hsub, hop'])
      (by
        intro eta heta t ht hcontact hqx hsecondRaw
        have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
        have hslice : we t = w t := hwe_eq htIcc
        have hqC : IsCUnifBdd (we t) := by
          rw [hslice]
          exact htrap.slice_cunif htIcc
        have hqQ : ∀ y, we t y ∈ Set.Icc (0 : ℝ) Q := by
          intro y
          rw [hslice]
          exact ⟨htrap.nonneg htIcc y, htrap.le_M htIcc y⟩
        have hcontact' : we t X ≤ A X := by linarith
        have hwe2 : ContDiff ℝ 2 (we t) := hspace ht
        have hsecond : -iteratedDeriv 2 (we t) X ≤ eta := by
          have heq : iteratedDeriv 2 (we t) X =
              deriv (deriv (we t)) X := by
            simp [iteratedDeriv_succ, iteratedDeriv_zero]
          rw [heq]
          exact hsecondRaw.le
        have hop0 := paperWaveOperator_const_diff_le_of_approx_contact_abs
          p (c := c) (Q := Q) (M := Q) (d := A X) (eta := eta)
          (x := X) (q := we t) hQ0 hQpos heta.le hqC hqQ
          (hA_mem X) hcontact' hqx hsecond
        have hop0' :
            paperWaveOperator p c (we t) (fun _ : ℝ => A X) X -
                paperWaveOperator p c (we t) (we t) X ≤
              C0 * (A X - we t X) + E * eta := by
          simpa only [C0, E] using hop0
        have hC0C : C0 ≤ C := by
          dsimp only [C]
          exact le_add_of_nonneg_right hcross_nonneg
        have hgap0 : 0 ≤ A X - we t X := sub_nonneg.mpr hcontact'
        have hop : paperWaveOperator p c (we t) (fun _ : ℝ => A X) X -
              paperWaveOperator p c (we t) (we t) X ≤
            C * (A X - we t X) + E * eta := by
          exact hop0'.trans (add_le_add
            (mul_le_mul_of_nonneg_right hC0C hgap0) le_rfl)
        have hdpos : 0 < A X :=
          lowerBarrierPlateau_pos hcond.hκ0 hgap hDpos X
        have hχ1 : p.χ < 1 := by linarith [hcond.chi_lt_half]
        have hsub : 0 ≤
            paperWaveOperator p c (we t) (fun _ : ℝ => A X) X := by
          have hsubActual := paperWaveOperator_const_subsolution_nonneg_pos_scaled
            p (c := c) hcond.hχ_nonneg hχ1 hcond.hα_eq hcond.hκ0
              hQpos hQχ hdpos
              ((hplateau X).trans (chiPosTrapPlateauFloor_le_one p Q))
              (chiPosTrapPlateauFloor_cap p hχ1 (hplateau X))
              htrap htIcc X
          simpa only [hslice] using hsubActual
        have htimeDeriv := (hasDerivAt_const t (A X)).sub
          (htimeOp (t := t) (x := X) ht)
        have htimeEq : deriv (fun s : ℝ => A X - we s X) t =
            -paperWaveOperator p c (we t) (we t) X := by
          calc
            deriv (fun s : ℝ => A X - we s X) t =
                0 - paperWaveOperator p c (we t) (we t) X :=
              htimeDeriv.deriv
            _ = -paperWaveOperator p c (we t) (we t) X := zero_sub _
        rw [htimeEq]
        linarith [hsub, hop])
  intro t ht x
  have hresult := hcomparison t ht x
  rw [hwe_eq ht] at hresult
  simpa only [A, w] using hresult
