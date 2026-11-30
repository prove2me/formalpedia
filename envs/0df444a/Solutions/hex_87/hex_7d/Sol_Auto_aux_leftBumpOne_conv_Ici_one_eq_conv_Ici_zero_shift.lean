-- Prove2me | solution 1 for Auto.aux_leftBumpOne_conv_Ici_one_eq_conv_Ici_zero_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:50:10.503909+00:00
-- url     : https://prove2.me/submissions/615e9ef6-bedd-4f59-9ff0-a2d3fcda5571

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
namespace Auto
theorem _root_.solution (g : ℝ → ℝ) (x : ℝ) :
    Auto.aux_realConvolution
      (Auto.aux_indicator (Set.Ici 1)) g x =
      Auto.aux_realConvolution
        (Auto.aux_indicator (Set.Ici 0)) g (x - 1) := by
  unfold Auto.aux_realConvolution
  let G : ℝ → ℝ := fun y =>
    Auto.aux_indicator (Set.Ici 1) y * g (x - y)
  have hemb : MeasurableEmbedding (fun z : ℝ => (1 : ℝ) + z) := by
    apply Continuous.measurableEmbedding
    · fun_prop
    · intro u v huv
      linarith
  have hmp := measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
  have h := hmp.integral_comp hemb G
  calc
    (∫ y : ℝ, Auto.aux_indicator (Set.Ici 1) y *
        g (x - y)) = ∫ z : ℝ, G (1 + z) := h.symm
    _ = ∫ z : ℝ,
        Auto.aux_indicator (Set.Ici 0) z *
          g ((x - 1) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [G]
      have hind : Auto.aux_indicator (Set.Ici 1) (1 + z) =
          Auto.aux_indicator (Set.Ici 0) z := by
        unfold Auto.aux_indicator
        by_cases hz : 0 ≤ z <;> simp [hz]
      rw [hind]
      congr 1
      ring_nf
end Auto
