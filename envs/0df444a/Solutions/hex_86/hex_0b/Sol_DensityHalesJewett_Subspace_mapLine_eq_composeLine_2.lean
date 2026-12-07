-- Prove2me | solution 2 for DensityHalesJewett.Subspace.mapLine_eq_composeLine
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:03:10.506135+00:00
-- url     : https://prove2.me/submissions/532c53e1-2e35-49c2-b20a-7faf59af77b1

module
public import Definitions.hex_ad.hex_56.Def_DensityHalesJewett_Word
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
set_option autoImplicit true
@[expose] public section
public section
open Finset Function
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Subspace
variable {η α ι : Type*}
theorem solution [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    mapLine V l = composeLine V l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
