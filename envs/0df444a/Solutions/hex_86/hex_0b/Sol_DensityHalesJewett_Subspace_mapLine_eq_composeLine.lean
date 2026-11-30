-- Prove2me | solution 1 for DensityHalesJewett.Subspace.mapLine_eq_composeLine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:22.576249+00:00
-- url     : https://prove2.me/submissions/96f88095-0de9-4353-9718-426fac1175e9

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
namespace DensityHalesJewett.Subspace
theorem _root_.solution [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    mapLine V l = composeLine V l :=
  rfl
end DensityHalesJewett.Subspace
