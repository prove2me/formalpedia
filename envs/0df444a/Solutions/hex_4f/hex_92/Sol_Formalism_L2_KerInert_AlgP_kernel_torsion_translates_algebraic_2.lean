-- Prove2me | solution 2 for Formalism.L2.KerInert.AlgP.kernel_torsion_translates_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:51:56.98448+00:00
-- url     : https://prove2.me/submissions/c2388658-18f1-497a-a211-16ea7120fee0

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_78.hex_62.Thm_Formalism_L2_KerInert_AlgP_klein_forms_algebraic
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_KerInert_AlgP_kerTransAll_of_kleinAll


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
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution : KerTransAll := kerTransAll_of_kleinAll klein_forms_algebraic
end Formalism.L2.KerInert.AlgP
