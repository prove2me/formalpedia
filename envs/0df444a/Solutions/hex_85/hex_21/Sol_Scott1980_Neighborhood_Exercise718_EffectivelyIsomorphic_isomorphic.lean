-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise718.EffectivelyIsomorphic.isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:49.524134+00:00
-- url     : https://prove2.me/submissions/95eff448-ee22-4586-8346-af86396087b1

import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise718
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}
namespace Scott1980.Neighborhood.Exercise718
namespace EffectivelyIsomorphic
theorem _root_.solution {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}
    {P : ComputablePresentation V} {Q : ComputablePresentation W}
    (h : EffectivelyIsomorphic P Q) : V ≅ᴰ W :=
  h.elim fun e => ⟨e.toDomainIso⟩
end EffectivelyIsomorphic
end Scott1980.Neighborhood.Exercise718
