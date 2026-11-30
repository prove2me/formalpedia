-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleiman_proof_6120e34e8292
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:42:44.141693+00:00
-- url     : https://prove2.me/submissions/4fc3a909-2853-4b63-a880-ed7f9701f548

import Mathlib
import Definitions.hex_da.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleiman
import Definitions.hex_b1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleimanLow
import Definitions.hex_27.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleimanTop
import Definitions.hex_a0.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedKleiman
import Theorems.hex_35.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedKleiman_atDim_of_steps_0f1ed53f0e89

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace MixedKleiman
theorem _root_.solution (hL : MixedKleimanLow.Statement) (hT : MixedKleimanTop.Statement) :
    MixedKleiman.Statement := by
  intro K _ ι _ P P0 d M A a II hII h1 hP h0 hsM hnM hcM hhM haA hsA hmA hcA j hj
  exact MixedKleiman.atDim_of_steps hL hT d K ι P P0 M A a II hII h1 hP h0 hsM hnM hcM hhM haA hsA hmA hcA j hj
end MixedKleiman
end GroundTheory.Heights₂.Heights.HilbertSamuel
