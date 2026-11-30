-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.tie_pos_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:53:28.280282+00:00
-- url     : https://prove2.me/submissions/81be7bcd-b584-431d-8781-5483087f1419

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot 3 2 = 1 := by decide
end TunnellMap.LagrangeGaussTests
