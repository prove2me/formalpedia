-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.isLocPt_toStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:53:12.434916+00:00
-- url     : https://prove2.me/submissions/94a537fc-fcfd-4567-b779-34a8712b9acb

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Theorems.hex_b2.hex_cc.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_isLocalPoint_to_standard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (r : ℕ) (g : ℝ) (hg : 0 < g) (P : C.LPt) (i : ℕ) (hP : D.IsLocPt P i) :
    D.IsLocPt (D.toStd r g 1 P) i :=
  ⟨isLocalPoint_to_standard r g hg 1 P hP.1, by rw [ptSize_toStd]; exact hP.2⟩
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
