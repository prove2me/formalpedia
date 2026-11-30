-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_tr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:20.336112+00:00
-- url     : https://prove2.me/submissions/0e8fdc98-562f-4522-8c53-744491b943cd

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Theorems.hex_c6.hex_7b.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_U
import Theorems.hex_6c.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_ext
import Theorems.hex_13.hex_df.Thm_P2M_Formalism_MainNotions_BridgeLemma_rep_one_apply__82eee66578c4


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
theorem _root_.solution : X.σs 1 = 1 := by
  refine pj_tr_ext X hX _ _ fun x => ?_
  rw [hX.2.1.2.2.1.2.1]
  show X.tens _ = X.tens x
  congr 1
  funext v
  exact rep_one_apply' (homOf (X.σ v) (pj_tr_U X hX v)) (x v)
end Formalism.MainNotions.LeviCoordinates
