-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.phi_zero_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:08:40.86164+00:00
-- url     : https://prove2.me/submissions/70822d48-b8fc-4e18-a3c7-f85166416105

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_55.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatNormBound
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Theorems.hex_87.hex_96.Thm_Formalism_FourierDecayAlt_P_PBI_cpt_of_fibre
import Theorems.hex_b1.hex_1c.Thm_Formalism_FourierDecayAlt_P_PBI_support_phi_zero_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open MeasureTheory Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.Phi0Support := by
  intro k r Wp Wq _ _ _ _ Bs ν' m₀ μ0 μ0' sec F hμ0 hμ0' hsec hF
  exact PBI.cpt_of_fibre Bs F hF (PBI.phi0 Bs μ0 μ0' sec F)
    (fun Z hZ => PBI.support_phi_zero_subset Bs ν' m₀ μ0 μ0' hμ0 hμ0' sec hsec F Z hZ)
end Formalism.FourierDecayAlt.P
