-- Prove2me | solution 1 for GlobalTheory.T.exists_open_avoiding_non_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:28:51.610192+00:00
-- url     : https://prove2.me/submissions/159910f7-5977-466c-a4a0-053ad587e41d

import Mathlib
import Definitions.hex_44.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenAvoidingNonGeneric
import Mathlib
import Definitions.hex_64.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenAvoidingNonGenericStatement
import Theorems.hex_b9.hex_f1.Thm_GlobalTheory_shrink_nbhd_generise_centre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsLocallyNoetherian X] (P : X → Prop) (G : Set X), IsOpen G → ∀ (U : X.Opens) (z : X), z ∈ U → (∀ q ∈ U, P q → ∀ η : X, η ⤳ q → η ≠ q → η ∈ G) → ∃ V : X.Opens, V ≤ U ∧ z ∈ V ∧ ∀ q ∈ V, P q → q ∈ G ∨ q ⤳ z := by
  first | exact @GlobalTheory.shrink_nbhd_generise_centre | exact GlobalTheory.shrink_nbhd_generise_centre | (intros; apply GlobalTheory.shrink_nbhd_generise_centre <;> assumption)
end _root_.GlobalTheory.T
