-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.tie_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:53:16.629288+00:00
-- url     : https://prove2.me/submissions/c5232172-93d6-4c2f-9214-98c100a5e540

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot (-1) 2 = 0 := by decide
end TunnellMap.LagrangeGaussTests
