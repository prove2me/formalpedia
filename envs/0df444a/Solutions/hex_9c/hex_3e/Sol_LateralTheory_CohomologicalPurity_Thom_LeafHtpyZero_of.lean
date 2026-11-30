-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafHtpyZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:42.50078+00:00
-- url     : https://prove2.me/submissions/15b5e523-d6ca-4f26-8a2b-a2d441943114

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_95.hex_80.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyZeroPf
import Theorems.hex_86.hex_01.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyZeroPf_eqv_of_iso
import Theorems.hex_d5.hex_0e.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyZeroPf_off_bot_empty
import Theorems.hex_bb.hex_85.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyZeroPf_isIso_of_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution : LeafHtpyZero := by
  intro _ q _ A _ h i
  have : IsEmpty (off A ⊥) := HtpyZeroPf.off_bot_empty A ⊥ rfl
  have : IsEmpty (off (Polynomial A) ((⊥ : Ideal A).map Polynomial.C)) :=
    HtpyZeroPf.off_bot_empty _ _ (Ideal.map_bot)
  have : IsEmpty (off A ⊥).toScheme := inferInstanceAs (IsEmpty (off A ⊥))
  have : IsEmpty (off (Polynomial A) ((⊥ : Ideal A).map Polynomial.C)).toScheme :=
    inferInstanceAs (IsEmpty (off (Polynomial A) ((⊥ : Ideal A).map Polynomial.C)))
  have := HtpyZeroPf.isIso_of_empty
    ((Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))).resLE _ _ h)
  exact HtpyZeroPf.eqv_of_iso _ _
end LateralTheory.CohomologicalPurity.Thom
