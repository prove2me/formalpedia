-- Prove2me | solution 1 for PI.RepsIndep.Tr.coe_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:54:29.913269+00:00
-- url     : https://prove2.me/submissions/d03dbb32-91c4-43dd-af43-5d7d2cffdff0

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.RepsIndep.Tr
theorem _root_.solution (γ : S.V ≃ₗ[E] S.V) (L : Submodule (𝓞 E) S.V) :
    ((Formalism.HermitianLatticesTheory.gmap γ L : Submodule (𝓞 E) S.V) : Set S.V) = γ '' (L : Set S.V) := by
  rw [Formalism.HermitianLatticesTheory.gmap, Submodule.map_coe]
  rfl
end PI.RepsIndep.Tr
