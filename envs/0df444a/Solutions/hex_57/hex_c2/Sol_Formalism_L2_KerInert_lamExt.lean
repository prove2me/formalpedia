-- Prove2me | solution 1 for Formalism.L2.KerInert.lamExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:21.257244+00:00
-- url     : https://prove2.me/submissions/e64910ee-85d2-4422-b5d2-1ea67f094c83

import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_df.hex_16.Def_ReciprocityTheory_ReductiveGroups_LatticeEmbeddings_IotaPlaceB
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Theorems.hex_f7.hex_d8.Thm_Formalism_L2_KerInert_lattice_extension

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
theorem _root_.solution : LamExt := lattice_extension
end Formalism.L2.KerInert
