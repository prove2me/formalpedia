-- Prove2me | solution 1 for Formalism.L2.G.Cmp.locWCrit_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:56:24.127963+00:00
-- url     : https://prove2.me/submissions/f8f500ff-5eb9-4c1e-8419-f3caabc113a1

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Definitions.hex_ff.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorThird
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Theorems.hex_66.hex_b0.Thm_Formalism_L2_G_Cmp_locWBack_proved
import Theorems.hex_80.hex_77.Thm_Formalism_L2_G_Cmp_locWCrit_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain WithZero
variable {D : D7}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) : LocWCrit T :=
  locWCrit_of T (locWBack_proved T)
end Formalism.L2.G.Cmp
