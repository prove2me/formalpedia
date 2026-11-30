-- Prove2me | solution 1 for Scott1980.Neighborhood.D_inter_primrec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:03.368248+00:00
-- url     : https://prove2.me/submissions/fe7d87fd-821a-4638-a04a-2aee81a1db45

import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
import Theorems.hex_01.hex_e7.Thm_Domain_Recursive_primrec_appendListCode


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec (fun t => D_inter t.unpair.1 t.unpair.2) :=
  primrec_appendListCode
end Scott1980.Neighborhood
