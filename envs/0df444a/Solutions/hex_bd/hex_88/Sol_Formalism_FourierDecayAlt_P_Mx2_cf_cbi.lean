-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx2.cf_cbi
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:40:52.625454+00:00
-- url     : https://prove2.me/submissions/8ec39bfb-5496-475b-82cc-4fa0e2b420f2

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Theorems.hex_58.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx2_eci
import Theorems.hex_52.hex_41.Thm_Formalism_FourierDecayAlt_P_Mx2_vcb_vz
import Theorems.hex_35.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx2_vcb_vzb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx2
variable {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Mx2
theorem _root_.solution (m : Fin r) : CF ((coord (vcb m))⁻¹ : Fn r) := ⟨by rw [eci, if_neg (vcb_vz m).symm], by rw [eci, if_neg (vcb_vzb m).symm]⟩
end Formalism.FourierDecayAlt.P.Mx2
