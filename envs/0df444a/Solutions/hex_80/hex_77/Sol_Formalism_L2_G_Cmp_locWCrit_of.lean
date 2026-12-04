-- Prove2me | solution 1 for Formalism.L2.G.Cmp.locWCrit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:16:49.64617+00:00
-- url     : https://prove2.me/submissions/ed648303-1520-4cf3-99bd-546ae0127d27

import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Theorems.hex_b1.hex_3e.Thm_Formalism_L2_G_Cmp_locW_intAtW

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
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (h : LocWBack T) : LocWCrit T :=
  fun u w x => ⟨fun hx c => locW_intAtW T u w x hx c, h u w x⟩
end Formalism.L2.G.Cmp
