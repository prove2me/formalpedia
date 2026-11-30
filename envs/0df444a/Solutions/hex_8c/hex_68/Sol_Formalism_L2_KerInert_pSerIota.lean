-- Prove2me | solution 1 for Formalism.L2.KerInert.pSerIota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:35:49.295722+00:00
-- url     : https://prove2.me/submissions/d6ad4841-8f87-44a2-878a-fd7884d58ba1

import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_df.hex_16.Def_ReciprocityTheory_ReductiveGroups_LatticeEmbeddings_IotaPlaceB
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Theorems.hex_33.hex_9f.Thm_Formalism_L2_KerInert_power_series_embedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions
namespace Formalism.L2.KerInert
theorem _root_.solution : PSerIota := power_series_embedding
end Formalism.L2.KerInert
