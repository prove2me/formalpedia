-- Prove2me | solution 2 for QEC.Coding.BDL26NativeTriangleKeys.lookup_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:39.141473+00:00
-- url     : https://prove2.me/submissions/e7db8270-b0df-47ae-b8c7-18ecbb8fe03f

import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeTriangleKeys
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RandomPerturbation
open BDL26DecodingGraph
theorem solution (c : Code) : lookupRowsQ c []=(none,1,0) := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
