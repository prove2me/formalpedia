-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.tie_pos_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:51:37.025457+00:00
-- url     : https://prove2.me/submissions/1d51256e-982f-46df-96e7-2351fbf1f569

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot 1 2 = 0 := by decide
end TunnellMap.LagrangeGaussTests
