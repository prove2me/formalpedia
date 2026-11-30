-- Prove2me | solution 1 for Complex.sum_re_pos_of_mem_mvBetaConvergent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:45.948492+00:00
-- url     : https://prove2.me/submissions/9ddd5867-3d63-4d64-83bd-6bd1850d3dcd

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic

set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
namespace Complex
theorem _root_.solution [Nonempty ι] {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) : 0 < (∑ i, b i).re := by
  simpa using Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty
end Complex
