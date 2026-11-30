-- Prove2me | solution 1 for Auto.aux_lMultiplierPartialSum_boundary_tendsto_hMultiplier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:08.548412+00:00
-- url     : https://prove2.me/submissions/9d9b2190-4014-4a02-a410-4886e89b9d28

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_9a.hex_d8.Thm_Auto_lMultiplierAtScale_memDoubleSequence
public import Theorems.hex_fc.hex_8c.Thm_Auto_lMultiplierAtScale_tendsto_hMultiplier
public import Theorems.hex_0c.hex_1a.Thm_Auto_lMultiplierAtScale_tendsto_zero
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun N : ℕ => eLpNorm
      ((lMultiplierAtScale γ
          ((2 : ℝ) ^ (-(N : ℤ)) *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
        lMultiplierAtScale γ
          ((2 : ℝ) ^ (N : ℤ) *
            γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j) -
        hMultiplier γ i j) 1 volume) atTop (nhds 0) := by
  let aMinus : ℝ := γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)
  let aPlus : ℝ := γ.scales i 1 (j + (geometricDelta γ : ℤ))
  have haMinus : 0 < aMinus :=
    aux_spacedSequence_pos (γ.scales_spaced i 1) _
  have haPlus : 0 < aPlus :=
    aux_spacedSequence_pos (γ.scales_spaced i 1) _
  have hsmallScale : Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℤ)) * aMinus)
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    have hpow : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N)) atTop
        (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N) * aMinus)
        atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      simpa using Filter.TendstoNhdsWithinIoi.mul_const haMinus hpow
    refine hmul.congr' ?_
    filter_upwards [] with N
    simp [zpow_neg, zpow_natCast]
  have hlargeScale : Tendsto (fun N : ℕ => (2 : ℝ) ^ (N : ℤ) * aPlus)
      atTop atTop := by
    simpa only [zpow_natCast] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const haPlus
  have hsmall : Tendsto (fun N : ℕ => eLpNorm
      (lMultiplierAtScale γ ((2 : ℝ) ^ (-(N : ℤ)) * aMinus) i j -
        hMultiplier γ i j) 1 volume) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (lMultiplierAtScale_tendsto_hMultiplier γ i j).comp hsmallScale
  have hlarge : Tendsto (fun N : ℕ => eLpNorm
      (lMultiplierAtScale γ ((2 : ℝ) ^ (N : ℤ) * aPlus) i j) 1 volume)
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (lMultiplierAtScale_tendsto_zero γ i j).comp hlargeScale
  have hsum : Tendsto (fun N : ℕ => eLpNorm
      (lMultiplierAtScale γ ((2 : ℝ) ^ (-(N : ℤ)) * aMinus) i j -
        hMultiplier γ i j) 1 volume +
      eLpNorm (lMultiplierAtScale γ ((2 : ℝ) ^ (N : ℤ) * aPlus) i j) 1 volume)
      atTop (nhds 0) := by
    simpa using hsmall.add hlarge
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0)) hsum
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [] with N
    have hs : 0 < (2 : ℝ) ^ (-(N : ℤ)) * aMinus :=
      mul_pos (zpow_pos (by norm_num) _) haMinus
    have hl : 0 < (2 : ℝ) ^ (N : ℤ) * aPlus :=
      mul_pos (zpow_pos (by norm_num) _) haPlus
    have hSmallMeas : AEStronglyMeasurable
        (lMultiplierAtScale γ ((2 : ℝ) ^ (-(N : ℤ)) * aMinus) i j -
          hMultiplier γ i j) volume :=
      ((lMultiplierAtScale_memDoubleSequence γ hs i j).aux_continuous.sub
        (hMultiplier_memDoubleSequence γ i j).aux_continuous).aestronglyMeasurable
    have hLargeMeas : AEStronglyMeasurable
        (lMultiplierAtScale γ ((2 : ℝ) ^ (N : ℤ) * aPlus) i j) volume :=
      (lMultiplierAtScale_memDoubleSequence γ hl i j).aux_continuous.aestronglyMeasurable
    have hrew :
        (lMultiplierAtScale γ ((2 : ℝ) ^ (-(N : ℤ)) * aMinus) i j -
          lMultiplierAtScale γ ((2 : ℝ) ^ (N : ℤ) * aPlus) i j) -
          hMultiplier γ i j =
        (lMultiplierAtScale γ ((2 : ℝ) ^ (-(N : ℤ)) * aMinus) i j -
          hMultiplier γ i j) -
          lMultiplierAtScale γ ((2 : ℝ) ^ (N : ℤ) * aPlus) i j := by
      funext v
      simp only [Pi.sub_apply]
      ring
    rw [hrew]
    exact eLpNorm_sub_le hSmallMeas hLargeMeas (by norm_num)
end Auto
