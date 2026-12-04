-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.model_at_split_places_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:01:53.37359+00:00
-- url     : https://prove2.me/submissions/7de2acde-d85e-4f53-9880-71d5f53c8e39

import Definitions.hex_f8.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_ModelXiOfParts
import Definitions.hex_26.hex_ed.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_MovesComposeOfParts
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_9e.hex_c3.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Outright
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_68.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_self_dual_lattice
import Theorems.hex_c8.hex_95.Thm_Formalism_L2_PairingIndexBounds_Rec_modelXi_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.GL3Theta.modelXi D :=
  modelXi_of_parts Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.hermitian_form_integral_values Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.self_dual_lattice D
end Formalism.L2.PairingIndexBounds.Rec
