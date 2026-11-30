-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.IsEffectivelyGiven.toS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:00:56.339461+00:00
-- url     : https://prove2.me/submissions/ea304876-4bca-4914-a6d8-6db3d235c669

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
namespace Scott1980.Neighborhood
namespace NeighborhoodSystem.IsEffectivelyGiven
theorem _root_.solution {V : NeighborhoodSystem α}
    (h : V.IsEffectivelyGiven) : V.IsEffectivelyGivenS :=
  h.elim fun P => ⟨P.toScott⟩
end NeighborhoodSystem.IsEffectivelyGiven
end Scott1980.Neighborhood
