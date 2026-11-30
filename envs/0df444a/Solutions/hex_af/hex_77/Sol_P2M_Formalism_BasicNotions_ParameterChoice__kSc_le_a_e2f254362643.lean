-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__kSc_le_a_e2f254362643
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:33.039125+00:00
-- url     : https://prove2.me/submissions/ed7ab399-743f-4b21-8419-d7afd7942d44

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_39.hex_dc.Thm_P2M_Formalism_BasicNotions_Scale_w___le_a_2f8afd085374
import Theorems.hex_8e.hex_b6.Thm_Formalism_BasicNotions_Ranks_one_le_n

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.BasicNotions.ParameterChoice'
theorem _root_.solution (P : ParameterChoice' D L) : (D.R.k : ℝ) * L.Sc ≤ L.sc.a :=
  P.kS_le.trans (L.sc.w''_le_a _ D.R.one_le_n)
end Formalism.BasicNotions.ParameterChoice'
