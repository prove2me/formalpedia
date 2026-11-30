-- Prove2me | solution 1 for Auto.bootstrap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:13.985136+00:00
-- url     : https://prove2.me/submissions/c79c38e6-65eb-4b1d-bee3-dccf621f82bb

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_8e.hex_6a.Thm_Auto_aux_bootstrap_average_aestronglyMeasurable
public import Theorems.hex_9e.hex_77.Thm_Auto_aux_bootstrap_energy_core

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (J : ℕ) :
    twistedDyadicVariationEnergy (fun x ↦ phi x) (fun i x ↦ f i x) J ≤
      4 * ⨆ ks : {u : Fin J → ℤ // StrictMono u},
        ∑ j, eLpNorm
          (twistedAverageAtScale ((2 : ℝ) ^ (ks.1 j)) (fun x ↦ phi x)
            (fun i x ↦ f i x)) 2 volume ^ 2 := by
  have _hn : 2 ≤ n := hn
  unfold twistedDyadicVariationEnergy twistedDyadicJumpEnergy
  apply aux_bootstrap_energy_core
    (a := fun k ↦ eLpNorm
      (twistedAverageAtScale ((2 : ℝ) ^ k) (fun x ↦ phi x) (fun i x ↦ f i x)) 2 volume)
    (d := fun u v ↦ eLpNorm
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ u) (fun y ↦ phi y) (fun i y ↦ f i y) x -
        twistedAverageAtScale ((2 : ℝ) ^ v) (fun y ↦ phi y) (fun i y ↦ f i y) x) 2 volume)
  intro u v
  exact eLpNorm_sub_le
    (aux_bootstrap_average_aestronglyMeasurable phi f ((2 : ℝ) ^ u))
    (aux_bootstrap_average_aestronglyMeasurable phi f ((2 : ℝ) ^ v))
    (by norm_num)
end Auto
