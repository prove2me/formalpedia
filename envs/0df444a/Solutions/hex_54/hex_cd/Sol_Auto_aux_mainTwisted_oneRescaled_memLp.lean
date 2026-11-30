-- Prove2me | solution 1 for Auto.aux_mainTwisted_oneRescaled_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:51.657134+00:00
-- url     : https://prove2.me/submissions/e3c1fc4c-22f3-4a97-9eef-00882d68a12c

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
    MemLp (aux_oneRescaled t g) 2 volume := by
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
  have hmeas : AEStronglyMeasurable (g ∘ m) volume := by
    apply AEStronglyMeasurable.comp_aemeasurable
      hgmap.aestronglyMeasurable
    exact hm
  have hnorm : eLpNorm (g ∘ m) 2 volume < ∞ := by
    rw [← eLpNorm_map_measure hgmap.aestronglyMeasurable hm, hmap]
    exact hgscaled.2
  have hcomp : MemLp (g ∘ m) 2 volume := ⟨hmeas, hnorm⟩
  have heq : aux_oneRescaled t g = (t⁻¹) • (g ∘ m) := by
    funext x
    simp [aux_oneRescaled, m, Pi.smul_apply]
  rw [heq]
  exact hcomp.const_smul _
end Auto
