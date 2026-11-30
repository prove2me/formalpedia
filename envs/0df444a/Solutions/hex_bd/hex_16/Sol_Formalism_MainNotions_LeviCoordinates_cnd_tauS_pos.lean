-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_tauS_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:41:03.960257+00:00
-- url     : https://prove2.me/submissions/6f02d2ba-1f4b-4496-a5ed-99a54a660c27

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf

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
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (C₁ : ℝ) (hY : 2 ≤ cn_Y X) : 0 < cn_tauS X C₁ :=
  Real.rpow_pos_of_pos (by linarith) _
end Formalism.MainNotions.LeviCoordinates
