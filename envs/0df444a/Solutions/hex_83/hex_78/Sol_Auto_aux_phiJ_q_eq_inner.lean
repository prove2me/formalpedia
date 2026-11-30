-- Prove2me | solution 1 for Auto.aux_phiJ_q_eq_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:27:30.920823+00:00
-- url     : https://prove2.me/submissions/5c40f219-ae1e-47d1-9f73-9b9fbfb58489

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
theorem _root_.solution (theta p : ℝ → ℝ) (B : Set ℝ)
    (htheta_one : ∀ x ∈ B, theta x = 1) :
    Set.EqOn (aux_phiJ_q theta p) (fun x => √(2 - p x)) B := by
  intro x hx
  unfold aux_phiJ_q
  rw [htheta_one x hx]
  congr 1
  ring
end Auto
