-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_mul_eq_of_away_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:02:30.836859+00:00
-- url     : https://prove2.me/submissions/accd9f02-076a-4062-b4d2-d39227a011a0

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Theorems.hex_99.hex_4a.Thm_GroundTheory_PAdicHodge_ACris_exists_mul_pow_eq_of_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
namespace GroundTheory.PAdicHodge
theorem _root_.solution {A B F : Type*} [CommRing A] [CommRing B] [CommRing F] {r : A}
    {t : Localization.Away r} (ι : A →+* B) (ιP : Localization.Away r →+* B)
    (hP : ∀ a, ιP (algebraMap A _ a) = ι a) (φ : B →+* F) (ιB : Localization.Away t →+* F)
    (hB : ∀ x, ιB (algebraMap _ _ x) = φ (ιP x)) (u : Localization.Away t) :
    ∃ (w : A) (n m : ℕ), ιB u * φ (ιP t ^ n * ι r ^ m) = φ (ι w) := by
  obtain ⟨x, n, hx⟩ := ACris.exists_mul_pow_eq_of_away (φ.comp ιP) ιB hB u
  obtain ⟨w, m, hw⟩ := ACris.exists_mul_pow_eq_of_away ι ιP hP x
  refine ⟨w, n, m, ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply] at hx
  rw [map_mul, map_pow, ← mul_assoc, hx, ← map_mul, hw]
end GroundTheory.PAdicHodge
