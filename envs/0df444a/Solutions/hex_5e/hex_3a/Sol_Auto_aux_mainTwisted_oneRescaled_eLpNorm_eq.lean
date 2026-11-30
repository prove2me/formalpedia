-- Prove2me | solution 1 for Auto.aux_mainTwisted_oneRescaled_eLpNorm_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:52:14.250633+00:00
-- url     : https://prove2.me/submissions/cb6573a5-ae4c-4193-8622-d08fb1a7bb35

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {g : ℝ → ℝ} (hg : MemLp g 2 volume)
    {t : ℝ} (ht : 0 < t) :
    eLpNorm (aux_oneRescaled t g) 2 volume =
      ‖t⁻¹‖ₑ * ((ENNReal.ofReal t) ^ (1 / (2 : ℝ≥0∞)).toReal) *
        eLpNorm g 2 volume := by
  let m : ℝ → ℝ := fun x => t⁻¹ * x
  have hm : AEMeasurable m volume := by
    dsimp [m]
    fun_prop
  have hmap : Measure.map m volume = ENNReal.ofReal t • volume := by
    rw [show m = fun x : ℝ => t⁻¹ * x by rfl,
      Real.map_volume_mul_left (inv_ne_zero ht.ne')]
    simp [abs_of_pos ht]
  have hgscaled : MemLp g 2 (ENNReal.ofReal t • volume) :=
    hg.smul_measure (by simp)
  have hgmap : MemLp g 2 (Measure.map m volume) := by
    rw [hmap]
    exact hgscaled
  have heq : aux_oneRescaled t g = (t⁻¹) • (g ∘ m) := by
    funext x
    simp [aux_oneRescaled, m, Pi.smul_apply]
  rw [heq, eLpNorm_const_smul, ← eLpNorm_map_measure hgmap.aestronglyMeasurable hm,
    hmap, eLpNorm_smul_measure_of_ne_zero]
  · rw [smul_eq_mul]
    rw [mul_assoc]
  · exact ENNReal.ofReal_ne_zero_iff.mpr ht
end Auto
