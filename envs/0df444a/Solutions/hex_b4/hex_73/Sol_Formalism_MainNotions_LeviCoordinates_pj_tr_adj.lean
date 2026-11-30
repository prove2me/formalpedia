-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_tr_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:31:28.875308+00:00
-- url     : https://prove2.me/submissions/d0dada76-4f9a-468f-9ab9-0c91560456f7

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Theorems.hex_6c.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_ext
import Theorems.hex_07.hex_8d.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_zero
import Theorems.hex_0c.hex_e8.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_inner_pure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
include hX
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (g : X.I.Ginf) : ContinuousLinearMap.adjoint (X.σs g) ∘L X.σs g = 1 := by
  refine pj_tr_ext X hX _ _ fun x => ?_
  rw [← sub_eq_zero]
  refine pj_tr_zero X hX _ fun y => ?_
  rw [inner_sub_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    pj_tr_inner_pure X hX, one_apply_eq_self, sub_self]
end Formalism.MainNotions.LeviCoordinates
