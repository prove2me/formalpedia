-- Prove2me | solution 2 for MazurProof.RationalPointsN25QuotientKummerThreeF81.f81KummerB25_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:24.350214+00:00
-- url     : https://prove2.me/submissions/3876e3cc-2fe3-4481-ae0e-f9774e703720

import Definitions.hex_0e.hex_23.Def_N25_ExplicitF81Field
import Definitions.hex_15.hex_7a.Def_N25_ExplicitKummerThree
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81

open MazurProof
open MazurProof.RationalPointsN25QuotientKummerThreeF81
open MazurProof.RationalPointsN25QuotientWeilThree
open MazurProof.RationalPointsN25QuotientKummerThree
open scoped BigOperators
attribute [local instance] Fintype.decidableForallFintype
  Fintype.decidableExistsFintype
theorem solution :
    segreCoefficientB25Three f81FifthRoot25 = f81KummerB25 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
