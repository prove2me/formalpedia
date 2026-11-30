-- Prove2me | solution 1 for GlobalTheory.T.height_comap_flat_height_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:36:22.2733+00:00
-- url     : https://prove2.me/submissions/dcee3fb8-334f-4d83-b012-11933a55bad3

import Mathlib
import Definitions.hex_e6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightComapFlatHeightOne
import Mathlib
import Definitions.hex_88.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightComapFlatHeightOneStatement
import Theorems.hex_4e.hex_67.Thm_GlobalTheory_height_comap_eq_one_of_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A R : Type} [CommRing A] [IsDomain A] [CommRing R] (φ : A →+* R), φ.Flat → ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 → Q.comap φ ≠ ⊥ → (Q.comap φ).height = 1 := by
  first | exact @GlobalTheory.height_comap_eq_one_of_flat | exact GlobalTheory.height_comap_eq_one_of_flat | (intros; apply GlobalTheory.height_comap_eq_one_of_flat <;> assumption)
end _root_.GlobalTheory.T
