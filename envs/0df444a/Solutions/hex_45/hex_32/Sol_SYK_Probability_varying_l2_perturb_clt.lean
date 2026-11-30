-- Prove2me | solution 1 for SYK.Probability.varying_l2_perturb_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:04.954467+00:00
-- url     : https://prove2.me/submissions/e7488e33-889d-43e4-bf1a-ee5d457359ef

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
public import Theorems.hex_a2.hex_7b.Thm_SYK_Probability_varying_l1_perturb_clt
section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace SYK.Probability
private theorem integral_norm_le_Lp_norm {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : Lp ℝ 2 μ) : (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have hLp : eLpNorm (fun x => f x) 1 μ ≤ eLpNorm (fun x => f x) 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f)
  have hInt : Integrable (fun x => ‖f x‖) μ :=
    ((Lp.memLp f).integrable (by norm_num)).norm
  have hEq : (∫ x, ‖f x‖ ∂μ) = ENNReal.toReal (eLpNorm (fun x => f x) 1 μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have h := lintegral_coe_eq_integral (fun x => ‖f x‖₊) (by simpa using hInt)
    change (∫ x, ‖f x‖ ∂μ) =
      ENNReal.toReal (∫⁻ x, (‖f x‖₊ : ENNReal) ∂μ)
    rw [h]
    exact (ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg (f x))).symm
  rw [hEq, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hLp
end SYK.Probability
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.Probability
namespace SYK.Probability
theorem _root_.solution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μs : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μs n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X Y : (n : ℕ) → Ω n → ℝ) (Z : ℝ → ℝ)
    (hX : TendstoInDistribution X atTop Z μs ν)
    (hY : ∀ n, AEMeasurable (Y n) (μs n))
    (R : (n : ℕ) → Lp ℝ 2 (μs n))
    (hR : ∀ n, (R n : Ω n → ℝ) =ᵐ[μs n] fun ω => Y n ω - X n ω)
    (hNorm : Tendsto (fun n => ‖R n‖) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z μs ν := by
  have hErrInt (n : ℕ) : Integrable (fun ω => Y n ω - X n ω) (μs n) :=
    ((Lp.memLp (R n)).integrable (by norm_num)).congr (hR n)
  have hErrBound (n : ℕ) :
      (∫ ω, ‖Y n ω - X n ω‖ ∂μs n) ≤ ‖R n‖ := by
    have hNormAE :
        (fun ω => ‖Y n ω - X n ω‖) =ᵐ[μs n]
          (fun ω => ‖R n ω‖) :=
      (hR n).mono fun ω hω => (congrArg norm hω).symm
    rw [integral_congr_ae hNormAE]
    exact integral_norm_le_Lp_norm (μs n) (R n)
  have hErr : Tendsto (fun n => ∫ ω, ‖Y n ω - X n ω‖ ∂μs n)
      atTop (𝓝 0) := by
    exact squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _)
      hErrBound hNorm
  exact varying_l1_perturb_clt μs ν X Y Z hX hY hErrInt hErr
end SYK.Probability
