-- Prove2me | solution 1 for D1Bound5.oneSmallThirdRows_10_complete
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:25:53.525273+00:00
-- url     : https://prove2.me/submissions/e22cc5f1-62a5-457f-ae24-032adf85828a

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
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Theorems.hex_17.hex_bc.Thm_D1Bound5_oneSmallThirds_10_complete

section
namespace D1Bound5
open QuadInt



































theorem _root_.solution :
    OneSmallThirdRowProperty oneSmallPairA_10 oneSmallPairB_10 := by
  intro s hbound horder ha hb hpair
  have hm := oneSmallThirds_10_complete s hbound horder ha hb hpair
  simp only [oneSmallThirds_10, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact Or.inr ⟨13059, by unfold OneSmallRowMembership; decide +kernel⟩



























































end D1Bound5
end
