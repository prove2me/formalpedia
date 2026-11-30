-- Prove2me | solution 1 for Auto.aux_twistedAverage_sub_of_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:22.478904+00:00
-- url     : https://prove2.me/submissions/d94d6f79-4d47-4951-9ac0-e134f4752ef2

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_3d.hex_e3.Thm_Auto_aux_twistedAverage_add_of_memLp
public import Theorems.hex_49.hex_b3.Thm_Auto_aux_twistedAverage_neg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (u v : ℝ → ℝ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    twistedAverage (u - v) (fun i x ↦ f i x) =
      twistedAverage u (fun i x ↦ f i x) - twistedAverage v (fun i x ↦ f i x) := by
  rw [sub_eq_add_neg, aux_twistedAverage_add_of_memLp hn f u (-v) hu hv.neg,
    aux_twistedAverage_neg]
  rfl
end Auto
