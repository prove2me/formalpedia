-- Prove2me | solution 1 for ModelDimension.Near.Tend.mul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:47.791803+00:00
-- url     : https://prove2.me/submissions/7bea9540-8cec-4083-8204-389e26b220d3

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}
namespace ModelDimension.Near
namespace Tend
theorem _root_.solution {a : (S →+* K) → K} {b : K} (h : Tend V ψ a b) (d : K) :
    Tend V ψ (fun ψ' => a ψ' * d) (b * d) := by
  intro c hc
  by_cases hd : d = 0
  · exact Filter.Eventually.of_forall fun ψ' => by
      show valV V (a ψ' * d - b * d) < valV V c
      rw [hd, mul_zero, mul_zero, sub_self, map_zero]
      exact zero_lt_iff.mpr (valV_ne_zero hc)
  · filter_upwards [h (c / d) (div_ne_zero hc hd)] with ψ' h1
    have hvd : 0 < valV V d := zero_lt_iff.mpr (valV_ne_zero hd)
    have e : a ψ' * d - b * d = (a ψ' - b) * d := by ring
    rw [e, map_mul]
    have e2 : valV V c = valV V (c / d) * valV V d := by rw [← map_mul, div_mul_cancel₀ c hd]
    rw [e2]
    exact mul_lt_mul_of_pos_right h1 hvd
end Tend
end ModelDimension.Near
