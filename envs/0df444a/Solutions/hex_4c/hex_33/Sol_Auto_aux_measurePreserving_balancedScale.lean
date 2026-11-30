-- Prove2me | solution 1 for Auto.aux_measurePreserving_balancedScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:34:53.575133+00:00
-- url     : https://prove2.me/submissions/87539c7e-8cd8-4abc-8962-6b8715767c4c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (aux_balancedScale a) volume volume := by
  refine ⟨?_, ?_⟩
  · unfold aux_balancedScale
    fun_prop
  change Measure.map (aux_balancedScale a)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
    (volume : Measure ℝ).prod (volume : Measure ℝ)
  change Measure.map (Prod.map (fun x : ℝ => a⁻¹ * x) (fun y : ℝ => a * y))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
    (volume : Measure ℝ).prod (volume : Measure ℝ)
  rw [← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
    (by fun_prop) (by fun_prop)]
  rw [Real.map_volume_mul_left (inv_ne_zero ha.ne'),
    Real.map_volume_mul_left ha.ne']
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hinv : 0 < a⁻¹ := inv_pos.mpr ha
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [abs_of_pos ha, abs_of_pos hinv, ha.ne']
end Auto
