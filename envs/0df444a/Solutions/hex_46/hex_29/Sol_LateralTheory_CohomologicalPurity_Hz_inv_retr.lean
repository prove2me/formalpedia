-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.inv_retr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:35.809054+00:00
-- url     : https://prove2.me/submissions/95534e9c-1d2c-4504-b74e-d710ab3f9554

import Definitions.hex_a0.hex_b7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCut
import Definitions.hex_9e.hex_42.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInvPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A : Type} [CommRing A]
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution (I : Ideal A) (x : A) (hx : Ideal.Quotient.mk I x = 1) :
    ∃ r : Localization.Away x →+* A ⧸ I, r.comp (algebraMap A (Localization.Away x)) = Ideal.Quotient.mk I := by
  have hu0 : IsUnit (Ideal.Quotient.mk I x) := by rw [hx]; exact isUnit_one
  exact ⟨IsLocalization.Away.lift (S := Localization.Away x) (g := Ideal.Quotient.mk I) x hu0,
    IsLocalization.Away.lift_comp (S := Localization.Away x) x hu0⟩
end LateralTheory.CohomologicalPurity.Hz
