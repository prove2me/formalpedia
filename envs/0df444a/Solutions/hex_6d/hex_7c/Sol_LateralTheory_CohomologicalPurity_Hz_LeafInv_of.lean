-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.LeafInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:39:50.718239+00:00
-- url     : https://prove2.me/submissions/95b11674-2ede-4982-ad91-4d42f926da6c

import Definitions.hex_a0.hex_b7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCut
import Definitions.hex_9e.hex_42.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInvPf
import Theorems.hex_46.hex_29.Thm_LateralTheory_CohomologicalPurity_Hz_inv_retr
import Theorems.hex_ad.hex_e7.Thm_LateralTheory_CohomologicalPurity_Hz_inv_surj
import Theorems.hex_0a.hex_97.Thm_LateralTheory_CohomologicalPurity_Hz_inv_univ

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
theorem _root_.solution : LeafInv := by
  intro A _ I i hi
  have hx : Ideal.Quotient.mk I (1 + i) = 1 := by
    rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.2 hi, add_zero]
  refine ⟨Localization.Away (1 + i), inferInstance, algebraMap A (Localization.Away (1 + i)),
    ⟨?_, inv_retr I _ hx, inv_surj I _ hx, inv_univ I i hi⟩, IsLocalization.Away.algebraMap_isUnit (1 + i)⟩
  rw [RingHom.etale_algebraMap]
  exact Algebra.Etale.of_isLocalizationAway (1 + i)
end LateralTheory.CohomologicalPurity.Hz
