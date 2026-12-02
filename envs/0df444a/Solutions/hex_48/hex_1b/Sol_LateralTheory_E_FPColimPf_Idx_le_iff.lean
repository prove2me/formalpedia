-- Prove2me | solution 1 for LateralTheory.E.FPColimPf.Idx.le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:48:19.744+00:00
-- url     : https://prove2.me/submissions/ae94d98f-d281-4f73-826a-87f6502d2a2a

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
variable {R A}
namespace LateralTheory.E.FPColimPf
namespace Idx
theorem _root_.solution {i j : Idx R A} : i ≤ j ↔ i.s ⊆ j.s ∧ i.T ⊆ j.T := Iff.rfl
end Idx
end LateralTheory.E.FPColimPf
