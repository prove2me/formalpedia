-- Prove2me | solution 1 for MazurProof.RationalPointsN25QuotientKummerThreeF81.f81KummerB25_eq
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:16:05.495285+00:00
-- url     : https://prove2.me/submissions/94c2e5b8-eae6-45e3-9c26-a76e91810e3a

import Definitions.hex_0e.hex_23.Def_N25_ExplicitF81Field
import Definitions.hex_15.hex_7a.Def_N25_ExplicitKummerThree
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81
import Definitions.hex_69.hex_b7.Def_N25_ExplicitWeil
import Definitions.hex_5b.hex_9a.Def_N25_ExplicitWeilThreeDefs
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Theorems.hex_76.hex_c8.Thm_MazurProof_RationalPointsN25QuotientKummerThreeF81_f81_kummer_constants_correct

/-! Kummer fibre counts of the canonical model over the explicit 81-element field. -/

namespace MazurProof.RationalPointsN25QuotientKummerThreeF81

open MazurProof.RationalPointsN25QuotientWeilThree

open MazurProof.RationalPointsN25QuotientKummerThree

open scoped BigOperators

attribute [local instance] Fintype.decidableForallFintype
  Fintype.decidableExistsFintype

/-- The stored coefficient `B` agrees with the structural Kummer
coefficient, again interpreting the table's negative signs in
characteristic three. -/
theorem _root_.solution :
    segreCoefficientB25Three f81FifthRoot25 = f81KummerB25 := by
  rcases f81_kummer_constants_correct with ⟨-, -, -, h⟩
  rw [ternaryPow_f81Operations_eq_pow,
    ternaryPow_f81Operations_eq_pow,
    f81Operations_neg_eq, f81Operations_neg_eq,
    f81Operations_add_eq, f81Operations_add_eq,
    f81Operations_add_eq, f81Operations_one_eq] at h
  unfold segreCoefficientB25Three
  linear_combination h + (f81FifthRoot25 ^ 2 + f81FifthRoot25) *
    CharP.cast_eq_zero F81 3

end MazurProof.RationalPointsN25QuotientKummerThreeF81
