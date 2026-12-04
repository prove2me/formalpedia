-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.val_quot_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:48:45.360748+00:00
-- url     : https://prove2.me/submissions/0d045a76-2da9-41f2-b956-f80b1d3a5bd9

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {LL Kf O V W ι : Type} [Field LL] [Field Kf] [CommRing O] [Algebra O Kf] [AddCommGroup V] [Module LL V]
  [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] {e : LL →+* Kf}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (val : AddValuation LL (WithTop ℤ)) {a d : LL} (ha : a ≠ 0) (hle : val a ≤ val d) :
    0 ≤ val (a⁻¹ * d) := by
  have h1 : val d = val a + val (a⁻¹ * d) := by rw [← AddValuation.map_mul, mul_inv_cancel_left₀ ha]
  by_contra hneg
  rw [not_le] at hneg
  have hatop : val a ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact ha
  have h2 : val a + val (a⁻¹ * d) < val a + 0 := WithTop.add_lt_add_left hatop hneg
  rw [add_zero, ← h1] at h2
  exact absurd hle (not_le.2 h2)
end Formalism.MainNotions.G.CmpJ
