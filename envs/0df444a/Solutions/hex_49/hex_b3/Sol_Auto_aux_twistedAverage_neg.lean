-- Prove2me | solution 1 for Auto.aux_twistedAverage_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:04:33.313902+00:00
-- url     : https://prove2.me/submissions/7c7a22e9-12bc-40cc-8a7f-6dcfa5a189da

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (u : ℝ → ℝ) :
    twistedAverage (-u) (fun i x ↦ f i x) =
      -twistedAverage u (fun i x ↦ f i x) := by
  funext x
  unfold twistedAverage
  unfold aux_twistedAverage
  change (∫ s : ℝ, (-u s) * ∏ i,
      f i (x + s • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) =
    -(∫ s : ℝ, u s * ∏ i,
      f i (x + s • WithLp.toLp 2 (Pi.single i (1 : ℝ))))
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with s
  simp
end Auto
