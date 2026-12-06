-- Prove2me | solution 2 for Formalism.L2.KerInert.one_theta_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:53.959052+00:00
-- url     : https://prove2.me/submissions/e0f9fef3-23a2-43b6-82e9-1fbb1497a739

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_c7.hex_de.Thm_Formalism_L2_KerInert_MMOnb_oneCopyOrth_of
import Theorems.hex_6b.hex_d5.Thm_Formalism_L2_KerInert_MMOnb_gram_schmidt_unit_vector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert
namespace Formalism.L2.KerInert
theorem _root_.solution : OneCopyOrth := MMOnb.oneCopyOrth_of MMOnb.gram_schmidt_unit_vector
end Formalism.L2.KerInert
