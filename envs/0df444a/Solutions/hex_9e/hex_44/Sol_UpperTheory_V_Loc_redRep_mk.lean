-- Prove2me | solution 1 for UpperTheory.V.Loc.redRep_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:05:19.839662+00:00
-- url     : https://prove2.me/submissions/031607ce-4f2f-42b0-a743-930efee2da31

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open ReciprocityTheory.Gal
namespace UpperTheory.V.Loc
theorem _root_.solution {l : ℕ} [Fact l.Prime] {G X : Type} [Group G] [AddCommGroup X] [Module ℤ_[l] X]
    (ρ : Representation ℤ_[l] G X) (m : ℕ) (g : G) (x : X) :
    redRep ρ m g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) := rfl
end UpperTheory.V.Loc
