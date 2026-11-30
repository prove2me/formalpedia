-- Prove2me | solution 1 for Auto.aux_normASum_twistedAverage_eq_E1Kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:25.903613+00:00
-- url     : https://prove2.me/submissions/2274d344-aa5e-44ec-86b8-33578d74e3d9

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_60.hex_18.Thm_Auto_aux_normASum_E1_integral_eq_real

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (chi : ℝ → ℝ) (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    twistedAverage chi (fun i x ↦ f i x) x =
      ∫ s : EuclideanSpace ℝ (Fin 1), chi (s 0) * ∏ i,
        f i (x + (s 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
  unfold twistedAverage
  unfold aux_twistedAverage
  exact (aux_normASum_E1_integral_eq_real (fun t : ℝ => chi t * ∏ i,
    f i (x + t • WithLp.toLp 2 (Pi.single i (1 : ℝ))))).symm
end Auto
