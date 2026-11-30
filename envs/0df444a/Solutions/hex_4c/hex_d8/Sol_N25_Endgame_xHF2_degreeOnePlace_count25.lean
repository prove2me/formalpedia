-- Prove2me | solution 1 for N25.Endgame.xHF2_degreeOnePlace_count25
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:24:29.727521+00:00
-- url     : https://prove2.me/submissions/fbbc024f-5680-4b5f-ad93-75820aebd457

import Definitions.hex_19.hex_e6.Def_N25_FiniteBaseFunctionFields
import Definitions.hex_67.hex_f0.Def_N25_CanonicalModularDictionaryGoodCharacteristic
import Definitions.hex_ad.hex_73.Def_AlgebraicCurve_PlaceFieldEquiv
import Theorems.hex_a6.hex_c7.Thm_N25_Endgame_canonicalF2_degreeOnePlace_count25
import Definitions.hex_70.hex_66.Def_N25_CanonicalPointPlaces
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_0d.hex_28.Def_N25_ExplicitBinaryFieldSemantics
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic
import Definitions.hex_0b.hex_1f.Def_N25_ExplicitF16Field
import Definitions.hex_a1.hex_da.Def_N25_NormalizedPointPredicates
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81
import Theorems.hex_06.hex_2d.Thm_N25_Endgame_xHGood_degreeOnePlace_card_eq_canonical25

/-! Transport of the full canonical place census to the specified modular finite forms. -/
noncomputable section

namespace N25.Endgame

open N25

open MazurProof.RationalPointsN25QuotientWeilThree

/-- The binary modular finite form has exactly five degree-one places. -/
theorem _root_.solution :
    Nat.card {P : AlgebraicCurve.Place (ZMod 2) F₂25 // P.deg = 1} = 5 := by
  rw [xHGood_degreeOnePlace_card_eq_canonical25 2 (Or.inl rfl)]
  exact canonicalF2_degreeOnePlace_count25

end N25.Endgame
