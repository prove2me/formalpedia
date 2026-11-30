-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62Regular.mem_treeLang
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:35:44.091694+00:00
-- url     : https://prove2.me/submissions/9830b47b-545d-4d27-bb91-5881d779b9a2

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution {a : Tree n} {σ : List (Fin n)} : σ ∈ treeLang a ↔ a σ = true := Iff.rfl
end Scott1980.Neighborhood.Example62Regular
