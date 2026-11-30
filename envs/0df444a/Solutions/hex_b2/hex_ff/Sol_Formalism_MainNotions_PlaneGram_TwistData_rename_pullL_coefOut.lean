-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.TwistData.rename_pullL_coefOut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T11:40:59.703031+00:00
-- url     : https://prove2.me/submissions/fd6abf88-9548-46e6-bcc1-da4c4bfbc16d

import Definitions.hex_ca.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MonomialMemPolKSg
import Definitions.hex_dd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_RenamePullLCoefOut
import Theorems.hex_36.hex_38.Thm_Formalism_MainNotions_PlaneGram_TwistData_pullL_coefOut
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_PlaneGram_TwistData_mapDomain_pullE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.TwistData
variable {K : Type} [Field K] (D : TwistData K) (j : Fin D.J)
namespace Formalism.MainNotions.PlaneGram.TwistData
theorem _root_.solution (μ : D.EM) (Z : MvPolynomial (D.ML × Fin D.r) K) :
    rename (Prod.map (D.e0 j) id) (D.pullL j (coefOut (D.outSeg j) μ Z)) = coefOut (D.outSeg j) μ Z := by
  rw [pullL_coefOut, map_sum]
  unfold coefOut
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs
  · rw [rename_monomial, mapDomain_pullE]
  · rw [map_zero]
end Formalism.MainNotions.PlaneGram.TwistData
