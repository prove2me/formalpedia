-- Prove2me | solution 1 for P2M_RH_DiscreteGroups_sglob_LConv_corner_one_1c7fb3f0cdf4d1d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:22.50434+00:00
-- url     : https://prove2.me/submissions/ecdfa1d0-4cb4-4cd4-9da3-e19b111e477b

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_e1.hex_ac.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] {m : ℕ}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution : corner (1 : GL (Fin m) k) = 1 :=
  map_one (emb₂ k (stdSum (rfl : m + 1 = m + 1)))
end DiscreteGroups.sglob.LConv
