-- Prove2me | solution 1 for Scott1980.Neighborhood.idxchain_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:48.082138+00:00
-- url     : https://prove2.me/submissions/f80e9472-10e1-4a69-a0f9-080150827be6

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_64.hex_d5.Thm_Scott1980_Neighborhood_interFrom_eq_of_foldl

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
namespace Scott1980.Neighborhood
theorem _root_.solution {js : List ℕ} (h : V.mem (interFrom P V.master js)) :
    P.X (idxchain P js) = interFrom P V.master js :=
  interFrom_eq_of_foldl P js V.master P.masterIdx P.masterIdx_spec V.master_mem h
end Scott1980.Neighborhood
