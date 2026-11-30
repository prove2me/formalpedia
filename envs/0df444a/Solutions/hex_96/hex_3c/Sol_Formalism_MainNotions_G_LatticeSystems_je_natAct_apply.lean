-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_natAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:36:43.596854+00:00
-- url     : https://prove2.me/submissions/2653630f-251b-48af-8d49-34497b7e2162

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (A : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (x : G.P.Xsp) :
    G.P.natAct A x = (∏ v, ∏ s, (je_g G v (A v) s).det ^ (-(lamAt (G.P.lam0 v) s (Fin.last G.P.m)))) •
      G.P.subst (fun v s => G.P.gPos v s ((A v)⁻¹ : GL (Fin (G.P.m + 1)) (G.P.Qq v))) x := rfl
end Formalism.MainNotions.G.LatticeSystems
