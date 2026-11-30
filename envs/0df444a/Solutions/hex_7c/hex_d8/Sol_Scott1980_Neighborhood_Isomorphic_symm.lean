-- Prove2me | solution 1 for Scott1980.Neighborhood.Isomorphic.symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:11:08.421215+00:00
-- url     : https://prove2.me/submissions/73b2f4bd-7f36-4846-ba2e-fb1ddf809842

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
namespace Isomorphic
theorem _root_.solution {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
    (h : V₀ ≅ᴰ V₁) : V₁ ≅ᴰ V₀ :=
  h.elim fun e => ⟨e.symm⟩
end Isomorphic
end Scott1980.Neighborhood
