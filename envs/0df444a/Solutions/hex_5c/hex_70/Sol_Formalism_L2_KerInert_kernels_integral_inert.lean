-- Prove2me | solution 1 for Formalism.L2.KerInert.kernels_integral_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:33.394853+00:00
-- url     : https://prove2.me/submissions/c08ecd30-ccc0-426f-a404-d4f01e319402

import Definitions.hex_50.hex_1f.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfApproxBasis
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Definitions.hex_3c.hex_bd.Def_Formalism_LocalToGlobal_InertKernelTheory_KernelsIntegralInert
import Theorems.hex_e8.hex_c2.Thm_Formalism_L2_KerInert_FrLocB_local_orthonormal_basis
import Theorems.hex_14.hex_da.Thm_Formalism_L2_KerInert_integral_inert_of_approx_basis
import Theorems.hex_4b.hex_ae.Thm_Formalism_L2_KerInert_local_orthonormal_basis
import Theorems.hex_e2.hex_f6.Thm_Formalism_L2_KerInert_weak_approximation_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.KerInert
theorem _root_.solution : IntInert := integral_inert_of_approx_basis weak_approximation_places local_orthonormal_basis
end Formalism.L2.KerInert
