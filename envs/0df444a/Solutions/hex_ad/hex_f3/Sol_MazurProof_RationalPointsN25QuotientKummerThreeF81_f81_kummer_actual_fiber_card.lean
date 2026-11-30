-- Prove2me | solution 1 for MazurProof.RationalPointsN25QuotientKummerThreeF81.f81_kummer_actual_fiber_card
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:16:09.470635+00:00
-- url     : https://prove2.me/submissions/ab24343a-316a-47f5-aeda-2ac8ff7d4623

import Definitions.hex_0e.hex_23.Def_N25_ExplicitF81Field
import Definitions.hex_15.hex_7a.Def_N25_ExplicitKummerThree
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81
import Theorems.hex_e9.hex_b9.Thm_MazurProof_RationalPointsN25QuotientWeilThree_ternary_extension_cardinalities
import Definitions.hex_69.hex_b7.Def_N25_ExplicitWeil
import Definitions.hex_5b.hex_9a.Def_N25_ExplicitWeilThreeDefs
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Theorems.hex_80.hex_42.Thm_MazurProof_RationalPointsN25QuotientKummerThree_canonicalKummerFiber_card_field81
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Theorems.hex_1a.hex_d5.Thm_MazurProof_RationalPointsN25QuotientKummerThreeF81_f81KummerFiberSize25_eq

/-! Kummer fibre counts of the canonical model over the explicit 81-element field. -/

namespace MazurProof.RationalPointsN25QuotientKummerThreeF81

open MazurProof.RationalPointsN25QuotientWeilThree

open MazurProof.RationalPointsN25QuotientKummerThree

open scoped BigOperators

attribute [local instance] Fintype.decidableForallFintype
  Fintype.decidableExistsFintype

/-- For every quotient parameter, the executable number is the actual
cardinality of the Kummer equation's fifth-power fibre. -/
theorem _root_.solution (t : F81) :
    Nat.card {r : F81 //
      r ^ 5 * canonicalKummerDenominator25Three f81FifthRoot25 t +
        canonicalKummerNumerator25Three f81FifthRoot25 t = 0} =
      f81KummerFiberSize25 t := by
  rw [f81KummerFiberSize25_eq]
  exact canonicalKummerFiber_card_field81 (K := F81)
    (e := f81FifthRoot25) (t := t)
    (by
      rw [Nat.card_eq_fintype_card]
      exact ternary_extension_cardinalities.2.2.2)

end MazurProof.RationalPointsN25QuotientKummerThreeF81
