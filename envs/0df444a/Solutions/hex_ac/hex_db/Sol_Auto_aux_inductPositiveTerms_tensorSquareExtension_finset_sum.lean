-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.tensorSquareExtension_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:38.140139+00:00
-- url     : https://prove2.me/submissions/35dce5bb-57b7-4fe2-aff0-eb8a1c7e988d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {k : ℕ}
    {α : Type*} (s : Finset α) (G : α → ℤ → MKernel k)
    (phi : ℤ → ℝ → ℝ) (j : ℤ) :
    tensorSquareExtension (k + 1) (by omega) (Fin.last k)
      (fun x => ∑ r ∈ s, G r j x) (phi j) =
      fun y => ∑ r ∈ s,
        tensorSquareExtension (k + 1) (by omega) (Fin.last k) (G r j) (phi j) y := by
  funext y
  unfold tensorSquareExtension
  rw [Finset.sum_mul]
end Auto.aux_inductPositiveTerms
