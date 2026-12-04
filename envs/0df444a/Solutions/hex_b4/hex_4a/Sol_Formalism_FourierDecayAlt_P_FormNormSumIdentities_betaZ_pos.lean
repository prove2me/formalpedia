-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.betaZ_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:35.832207+00:00
-- url     : https://prove2.me/submissions/32bb1be8-98c5-4af2-bf1c-66a92ac83a32

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant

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
theorem _root_.solution (κ : ℝ) (hκ : 0 < κ) (N : ℤ) : 0 < betaZ κ N :=
  Finset.prod_pos fun _ _ => zpow_pos (div_pos (zpow_pos hκ _) Real.pi_pos) _
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
