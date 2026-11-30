-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.nontie_pos_large
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:01:06.873462+00:00
-- url     : https://prove2.me/submissions/494bc9ef-ee8b-42d5-a055-353e239a4064

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot 7 5 = 1 := by decide
end TunnellMap.LagrangeGaussTests
