-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.stabilizer_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:53:36.129287+00:00
-- url     : https://prove2.me/submissions/0fd01280-3323-4455-913c-64c18957b252

import Definitions.hex_f1.hex_ff.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StabSplit
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Theorems.hex_b7.hex_1e.Thm_PI_StabSplit_FixW_fixed_point_subgroup
import Theorems.hex_8f.hex_c8.Thm_PI_StabSplit_fixed_point_subgroup
import Theorems.hex_d6.hex_02.Thm_PI_StabSplit_nilpotent_orthogonal_complement
import Theorems.hex_ee.hex_55.Thm_PI_StabSplit_stabilizer_splitting_of_parts
import Theorems.hex_0b.hex_95.Thm_PI_StabSplit_stabilizer_subgroup_flag
import Theorems.hex_e8.hex_c1.Thm_PI_StabSplit_unipotent_nilpotent_radical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C2.C1ii :=
  PI.StabSplit.stabilizer_splitting_of_parts PI.StabSplit.fixed_point_subgroup PI.StabSplit.stabilizer_subgroup_flag
    PI.StabSplit.unipotent_nilpotent_radical PI.StabSplit.nilpotent_orthogonal_complement
end Formalism.FourierDecayAlt.P
