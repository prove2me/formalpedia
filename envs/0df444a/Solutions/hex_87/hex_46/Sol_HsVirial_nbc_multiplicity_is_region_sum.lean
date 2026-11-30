-- Prove2me | solution 1 for HsVirial.nbc_multiplicity_is_region_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:55.731566+00:00
-- url     : https://prove2.me/submissions/d92865c8-f035-4d7c-bf61-e61808df64d3

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_8e.hex_de.Thm_HsVirial_nbc_volume_identity

set_option autoImplicit true
open HsVirial
namespace HsVirial
theorem _root_.solution {X T : Type}
    (points : List X) (trees : List T) (weight : X -> Nat)
    (region : T -> X -> Bool) :
    sumNat (points.map (fun x =>
      weight x * nbcMultiplicity trees region x)) =
      sumNat (trees.map (nbcRegionWeight points weight region)) := by
  exact nbc_volume_identity points trees weight region
end HsVirial
