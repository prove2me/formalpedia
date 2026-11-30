-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:05:40.693058+00:00
-- url     : https://prove2.me/submissions/281da345-b5f2-4ee6-a904-674396cbbda3

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (A B : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap β (A ⊔ B) = Formalism.HermitianLatticesTheory.gmap β A ⊔ Formalism.HermitianLatticesTheory.gmap β B := Submodule.map_sup _ _ _
end Formalism.L2.SG.Pf
