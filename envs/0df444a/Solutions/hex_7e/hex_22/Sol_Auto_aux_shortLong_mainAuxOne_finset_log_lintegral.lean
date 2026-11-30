-- Prove2me | solution 1 for Auto.aux_shortLong_mainAuxOne_finset_log_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:11:43.041442+00:00
-- url     : https://prove2.me/submissions/4e9759eb-7687-43c4-8233-f483a7eeefc0

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_85.hex_59.Thm_Auto_aux_shortLong_mainAuxOne_finset_pointwise
public import Theorems.hex_33.hex_d9.Thm_Auto_aux_shortLong_finset_log_integral_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (hpsi : aux_mainAuxiliaryHypotheses psi)
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J)
    (kappa : Finset ℤ) (hcard : kappa.card ≤ J + 1)
    (hmeas : ∀ k ∈ kappa,
      AEMeasurable (fun t ↦
        eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun x ↦ psi x)
          (fun i x ↦ f.1 i x)) 2 volume ^ (2 : ℝ))
        (volume.restrict (Set.Icc (1 : ℝ) 2))) :
    (∑ k ∈ kappa, ∫⁻ t in Set.Icc (1 : ℝ) 2,
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun x ↦ psi x)
        (fun i x ↦ f.1 i x)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ≤
      2 * ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  let F : ℤ → ℝ → ℝ≥0∞ := fun k t ↦
    eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun x ↦ psi x)
      (fun i x ↦ f.1 i x)) 2 volume ^ (2 : ℝ)
  refine aux_shortLong_finset_log_integral_le kappa F ?_
    (2 * ENNReal.ofReal (C_mainAuxOne n) *
      ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) ?_
  · intro k hk
    simpa [F] using hmeas k hk
  · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    simpa [F] using aux_shortLong_mainAuxOne_finset_pointwise hn psi hpsi f J hJ kappa hcard t ht
end Auto
