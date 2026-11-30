-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.tie_neg_five_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:56:42.806895+00:00
-- url     : https://prove2.me/submissions/60269c43-22ef-494c-8bcc-8ab5fa1469f1

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot (-10) 4 = -2 := by decide
end TunnellMap.LagrangeGaussTests
