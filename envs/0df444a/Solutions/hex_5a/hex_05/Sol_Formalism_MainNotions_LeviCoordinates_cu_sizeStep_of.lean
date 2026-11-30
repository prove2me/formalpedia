-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_sizeStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:08:58.187324+00:00
-- url     : https://prove2.me/submissions/fca95571-869a-46c1-add3-4060e8b36f81

import Definitions.hex_b3.hex_e4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReducedFacts
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Definitions.hex_4b.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
import Theorems.hex_eb.hex_81.Thm_Formalism_MainNotions_LeviCoordinates_cu_count_of_pack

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
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hn : 1 ≤ X.I.n) (S : CSize X) (hst : S.Strata)
    (hP : S.PackCount) (hI : S.Inv) (hL : S.Lip) (hN : S.LowN) : cu.SizeStep X :=
  ⟨S.tau1, fun y => (hst.2.2.2.2.2.1 y).1, hI, cu_count_of_pack X hn S hst hP, hL, hN⟩
end Formalism.MainNotions.LeviCoordinates
