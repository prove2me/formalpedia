-- Prove2me | solution 1 for NRR.BodySpace.parentAt_body_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:44:27.339215+00:00
-- url     : https://prove2.me/submissions/3ae66033-d6ce-46f8-8ee6-8b2be9eaa18b

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody

set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace
namespace NRR.BodySpace
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) {A : ℝ} (hAK : A ≤ K.area) :
    (parentAt K hAK).body.area = K.area :=
  rfl
end NRR.BodySpace
