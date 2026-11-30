-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise619.prodTok_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:12:58.177581+00:00
-- url     : https://prove2.me/submissions/6886a317-8114-4546-aade-18c5835a874d

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution : ∀ W, (prodTok D₀ D₁).mem W → W.Nonempty := by
  rintro W ⟨X, Y, _, _, rfl⟩; exact ⟨[], mem_prodTokNbhd_nil⟩
end Scott1980.Neighborhood.Exercise619
