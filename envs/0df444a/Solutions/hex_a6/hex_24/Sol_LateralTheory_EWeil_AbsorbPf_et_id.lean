-- Prove2me | solution 1 for LateralTheory.EWeil.AbsorbPf.et_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:37:07.899654+00:00
-- url     : https://prove2.me/submissions/17c189d2-2908-44a9-ab39-4ddf348a1308

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf
namespace LateralTheory.EWeil.AbsorbPf
theorem _root_.solution (A : CommRingCat.{0}) : Et (𝟙 A) := by
  change (𝟙 A : A ⟶ A).hom.Etale
  rw [CommRingCat.hom_id]
  exact (RingHom.etale_algebraMap (R := A) (S := A)).mpr inferInstance
end LateralTheory.EWeil.AbsorbPf
