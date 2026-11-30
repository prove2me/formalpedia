-- Prove2me | solution 1 for Auto.aux_twistedAverageAtScale_oneRescaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:22.740129+00:00
-- url     : https://prove2.me/submissions/315530ab-0dc5-4a84-92f0-f17849318c96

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
theorem _root_.solution {n : ℕ} (phi : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (t lambda : ℝ)
    (ht : 0 < t) (hlambda : 0 < lambda) :
    twistedAverageAtScale t (aux_oneRescaled lambda phi) f =
      twistedAverageAtScale (t * lambda) phi f := by
  unfold twistedAverageAtScale
  unfold aux_twistedAverageAtScale aux_twistedAverage aux_oneRescaled
  funext x
  congr 1
  funext s
  congr 1
  field_simp [ht.ne', hlambda.ne']
end Auto
