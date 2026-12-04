-- Prove2me | solution 1 for Formalism.L2.KerInert.admissible_all_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:24:10.121623+00:00
-- url     : https://prove2.me/submissions/80e5d9a8-13c7-48bc-a53a-ce5078aaa1ed

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_9a.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleAllLevels
import Theorems.hex_b2.hex_1e.Thm_Formalism_L2_G_Model_operators_preserve_lattices
import Theorems.hex_cb.hex_f5.Thm_Formalism_MainNotions_G_LatticeSystems_exponent_condition_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
namespace Formalism.L2.KerInert
theorem _root_.solution : Adm8All := fun D _ _ X =>
  ⟨Formalism.MainNotions.G.LatticeSystems.exponent_condition_holds D X.G, (Formalism.L2.G.Model.operators_preserve_lattices D X.G).2⟩
end Formalism.L2.KerInert
