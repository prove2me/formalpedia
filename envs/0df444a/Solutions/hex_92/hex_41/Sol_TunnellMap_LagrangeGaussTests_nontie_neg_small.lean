-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.nontie_neg_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:01:16.71947+00:00
-- url     : https://prove2.me/submissions/19dfa1eb-c8d0-4669-9435-70a0e6351595

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot (-3) 5 = -1 := by decide
end TunnellMap.LagrangeGaussTests
