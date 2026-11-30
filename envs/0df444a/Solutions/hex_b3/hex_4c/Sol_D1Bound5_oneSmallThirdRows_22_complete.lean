-- Prove2me | solution 1 for D1Bound5.oneSmallThirdRows_22_complete
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:20:20.178439+00:00
-- url     : https://prove2.me/submissions/6ca3007e-0f86-4e10-ba2c-2737ecc8b6a1

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_01.hex_93.Def_D1Bound5_OneSmallRows_Definitions
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Theorems.hex_a3.hex_2c.Thm_D1Bound5_oneSmallThirds_22_complete

section
namespace D1Bound5
open QuadInt



























































theorem _root_.solution :
    OneSmallThirdRowProperty oneSmallPairA_22 oneSmallPairB_22 := by
  intro s hbound horder ha hb hpair
  have hm := oneSmallThirds_22_complete s hbound horder ha hb hpair
  simp only [oneSmallThirds_22, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Or.inr ⟨1622, by unfold OneSmallRowMembership; decide +kernel⟩
  · exact Or.inr ⟨1622, by unfold OneSmallRowMembership; decide +kernel⟩



































end D1Bound5
end
