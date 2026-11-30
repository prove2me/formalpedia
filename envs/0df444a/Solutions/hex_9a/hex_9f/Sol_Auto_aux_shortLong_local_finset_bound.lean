-- Prove2me | solution 1 for Auto.aux_shortLong_local_finset_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:12:40.568979+00:00
-- url     : https://prove2.me/submissions/e0a30efc-2a22-48cd-825e-19239dfb8e10

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b0.hex_69.Thm_Auto_aux_shortLong_joint_measurable_twistedAverageAtScale
public import Theorems.hex_d1.hex_bb.Thm_Auto_aux_shortLong_local_variation_sq_le
public import Theorems.hex_3f.hex_7f.Thm_Auto_aux_shortLong_eLpNorm_sq_aemeasurable_of_joint
public import Theorems.hex_7e.hex_22.Thm_Auto_aux_shortLong_mainAuxOne_finset_log_lintegral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n)
    (tau : SchwartzMap ℝ ℝ) (htau : (tau : ℝ → ℝ) = aux_tBump phi)
    (htauHyp : aux_mainAuxiliaryHypotheses tau)
    (J : ℕ) (hJ : 0 < J) (kappa : Finset ℤ) (hcard : kappa.card ≤ J + 1) :
    ∑ k ∈ kappa,
      (finiteVariationSeminorm
        (fun s : aux_dyadicInterval k ↦
          aux_shortLong_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      2 * ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  have hterm (k : ℤ) :
      (finiteVariationSeminorm
        (fun s : aux_dyadicInterval k ↦
          aux_shortLong_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
        ∫⁻ t in Set.Icc (1 : ℝ) 2,
          eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun u ↦ tau u)
            (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
    have h := aux_shortLong_local_variation_sq_le hn phi f J k
    rw [← htau] at h
    exact h
  calc
    (∑ k ∈ kappa,
      (finiteVariationSeminorm
        (fun s : aux_dyadicInterval k ↦
          aux_shortLong_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ)) ≤
        ∑ k ∈ kappa, ∫⁻ t in Set.Icc (1 : ℝ) 2,
          eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun u ↦ tau u)
            (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
          apply Finset.sum_le_sum
          intro k hk
          exact hterm k
    _ ≤ 2 * ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
      apply aux_shortLong_mainAuxOne_finset_log_lintegral hn tau htauHyp f J hJ kappa hcard
      intro k hk
      let g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
        twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun u ↦ tau u)
          (fun i y ↦ f.1 i y) x
      have hjoint : AEStronglyMeasurable (fun tx : ℝ × EuclideanSpace ℝ (Fin n) ↦
          g tx.1 tx.2) (volume.prod volume) := by
        exact (aux_shortLong_joint_measurable_twistedAverageAtScale tau f.1 ((2 : ℝ) ^ k)
          |>.aestronglyMeasurable)
      have hsq := aux_shortLong_eLpNorm_sq_aemeasurable_of_joint g hjoint
      exact hsq.restrict
end Auto
