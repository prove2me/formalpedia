-- Prove2me | solution 1 for Auto.charDecomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:45.053131+00:00
-- url     : https://prove2.me/submissions/632eacca-14e7-4b4e-8fec-4db5d4beaa1d

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_76.hex_66.Thm_Auto_aux_char_partial_sum_eq_rescaled
public import Theorems.hex_a0.hex_4f.Thm_Auto_aux_char_translation_integral_norm_tendsto
public import Theorems.hex_61.hex_e4.Thm_Auto_aux_raw_approximate_identity_L2
public import Theorems.hex_e4.hex_39.Thm_Auto_aux_zpow_neg_nat_tendsto_zero_within
public import Theorems.hex_34.hex_4f.Thm_Auto_aux_indicator_Icc_data
public import Theorems.hex_5e.hex_92.Thm_Auto_aux_phi0_integral_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    aux_convergesInL2
      (fun N ↦ fun x ↦
        aux_realConvolution (aux_indicator (Set.Icc 0 1)) (fun y ↦ b.phi0 y) x +
          aux_integerIntervalSum
            (fun ell ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1))
              (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)))
            (-(N : ℤ)) (-1) x)
      (aux_indicator (Set.Icc 0 1)) := by
  rcases aux_indicator_Icc_data with ⟨hI, hImeas, hIbound⟩
  have hphi : Integrable (fun x : ℝ ↦ b.phi0 x) := b.phi0.integrable
  have hphiMeas : Measurable (fun x : ℝ ↦ b.phi0 x) := b.phi0.continuous.measurable
  have hmass : ∫ x : ℝ, b.phi0 x = 1 := aux_phi0_integral_one b
  have htrans := aux_char_translation_integral_norm_tendsto hI
  have happrox := aux_raw_approximate_identity_L2
    (aux_indicator (Set.Icc 0 1)) (fun x : ℝ ↦ b.phi0 x)
    hI hImeas hphi hphiMeas 1 hIbound hmass htrans
  have hscaled := happrox.comp aux_zpow_neg_nat_tendsto_zero_within
  unfold aux_convergesInL2
  apply Tendsto.congr' ?_ hscaled
  filter_upwards [eventually_ge_atTop 1] with N hN
  change eLpNorm (fun x =>
    aux_realConvolution (aux_indicator (Set.Icc 0 1))
      (aux_realRescaled ((2 : ℝ) ^ (-(N : ℤ))) (fun y ↦ b.phi0 y)) x -
        aux_indicator (Set.Icc 0 1) x) 2 volume = _
  rw [← aux_char_partial_sum_eq_rescaled b N hN]
end Auto
