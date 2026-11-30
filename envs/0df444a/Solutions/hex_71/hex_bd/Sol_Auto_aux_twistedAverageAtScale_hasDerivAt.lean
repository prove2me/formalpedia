-- Prove2me | solution 1 for Auto.aux_twistedAverageAtScale_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:58.631136+00:00
-- url     : https://prove2.me/submissions/99600f42-6edd-416a-9885-492a9407b86b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_8a.hex_83.Thm_Auto_twistedAverageAtScale_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun r ↦ twistedAverageAtScale r (fun u ↦ phi u) (fun i y ↦ f i y) x)
      (-t⁻¹ * twistedAverageAtScale t (aux_tBump phi) (fun i y ↦ f i y) x) t :=
  twistedAverageAtScale_hasDerivAt phi f x t ht
end Auto
