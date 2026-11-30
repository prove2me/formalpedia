-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.psiC_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:42:43.411606+00:00
-- url     : https://prove2.me/submissions/7722a0fa-8dbf-4557-8e48-7816186d825c

import Mathlib
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime]
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (ψ₀ : AddChar (ZMod g) Circle) (x : ZMod g) : psiC ψ₀ x = (ψ₀ x : ℂ) := rfl
end DiscreteGroups.sglob.DzFe
