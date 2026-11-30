-- Prove2me | solution 1 for Auto.aux_mainTwisted_scaleDiff_tendsto_zero_L2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:54:00.498053+00:00
-- url     : https://prove2.me/submissions/0335fbeb-b964-4c42-be95-f325645c142a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_54.hex_cd.Thm_Auto_aux_mainTwisted_oneRescaled_memLp
public import Theorems.hex_5e.hex_3a.Thm_Auto_aux_mainTwisted_oneRescaled_eLpNorm_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution
    {g : ℕ → ℝ → ℝ} (hmem : ∀ N, MemLp (g N) 2 volume)
    (hconv : Tendsto (fun N ↦ eLpNorm (g N) 2 volume) atTop (nhds 0))
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun N ↦ eLpNorm
      (aux_oneRescaled s (g N) - aux_oneRescaled r (g N)) 2 volume)
      atTop (nhds 0) := by
  let cs : ℝ≥0∞ := ‖s⁻¹‖ₑ * ((ENNReal.ofReal s) ^ (1 / (2 : ℝ≥0∞)).toReal)
  let cr : ℝ≥0∞ := ‖r⁻¹‖ₑ * ((ENNReal.ofReal r) ^ (1 / (2 : ℝ≥0∞)).toReal)
  have hnorms (N : ℕ) :
      eLpNorm (aux_oneRescaled s (g N)) 2 volume = cs * eLpNorm (g N) 2 volume := by
    simpa only [cs] using aux_mainTwisted_oneRescaled_eLpNorm_eq (hmem N) hs
  have hnormr (N : ℕ) :
      eLpNorm (aux_oneRescaled r (g N)) 2 volume = cr * eLpNorm (g N) 2 volume := by
    simpa only [cr] using aux_mainTwisted_oneRescaled_eLpNorm_eq (hmem N) hr
  have hcs : cs ≠ ∞ := by
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hcr : cr ≠ ∞ := by
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hss : Tendsto (fun N ↦ eLpNorm (aux_oneRescaled s (g N)) 2 volume)
      atTop (nhds 0) := by
    have hmul := ENNReal.Tendsto.const_mul hconv (Or.inr hcs)
    simpa only [hnorms, mul_zero] using hmul
  have hrr : Tendsto (fun N ↦ eLpNorm (aux_oneRescaled r (g N)) 2 volume)
      atTop (nhds 0) := by
    have hmul := ENNReal.Tendsto.const_mul hconv (Or.inr hcr)
    simpa only [hnormr, mul_zero] using hmul
  have hsum : Tendsto (fun N ↦ eLpNorm (aux_oneRescaled s (g N)) 2 volume +
      eLpNorm (aux_oneRescaled r (g N)) 2 volume) atTop (nhds 0) := by
    simpa using hss.add hrr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
  · intro N
    exact bot_le
  · intro N
    exact eLpNorm_sub_le
      (aux_mainTwisted_oneRescaled_memLp (hmem N) hs).aestronglyMeasurable
      (aux_mainTwisted_oneRescaled_memLp (hmem N) hr).aestronglyMeasurable (by norm_num)
end Auto
