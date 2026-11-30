-- Prove2me | solution 1 for Formalism.L2.Pj.eOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:49.963611+00:00
-- url     : https://prove2.me/submissions/17697e65-a224-4b72-893a-61651ae285c5

import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Theorems.hex_12.hex_77.Thm_Formalism_L2_Pj_toOF_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (hF : OFull D) (x : 𝓞 (FO D)) :
    D.what₂.embLL (D.what₂.OtoLL (eOf D hF x)) = ((x : FO D) : ℂ) := by
  have h1 : toOF D (eOf D hF x) = x := (RingEquiv.ofBijective (toOF D) (toOF_bij D hF)).apply_symm_apply x
  have h2 := toOF_coe D (eOf D hF x)
  rw [h1] at h2
  exact h2.symm
end Formalism.L2.Pj
