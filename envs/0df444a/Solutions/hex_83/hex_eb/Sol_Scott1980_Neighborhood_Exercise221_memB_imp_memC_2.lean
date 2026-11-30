-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise221.memB_imp_memC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:27:09.167981+00:00
-- url     : https://prove2.me/submissions/3965bc32-f541-4210-911c-1396fd7a7362

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_c6.hex_c6.Def_Scott1980_Neighborhood_Exercise221

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise221
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Exercise221
theorem _root_.solution {X : Set Str} (hX : B.mem X) : C.mem X := by
  obtain ⟨σ, rfl⟩ := hX; exact memC_cone σ
end Scott1980.Neighborhood.Exercise221
