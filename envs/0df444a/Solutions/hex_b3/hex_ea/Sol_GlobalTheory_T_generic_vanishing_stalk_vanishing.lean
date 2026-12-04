-- Prove2me | solution 1 for GlobalTheory.T.generic_vanishing_stalk_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:31:14.978957+00:00
-- url     : https://prove2.me/submissions/e63249d2-0c59-4196-946f-34450e335846

import Mathlib
import Definitions.hex_56.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericVanishingStalkVanishing
import Mathlib
import Definitions.hex_94.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericVanishingStalkVanishingStatement
import Theorems.hex_36.hex_81.Thm_GlobalTheory_CompanionTheory_Ggeo_germ_vanish_of_generic_dominated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsReduced X] (Ω O : Type) [Field Ω] [CommRing O] (ξ : Spec (CommRingCat.of Ω) ⟶ X), (∀ q : X, ξ (IsLocalRing.closedPoint Ω) ⤳ q) → ∀ (s₀ : X ⟶ Spec (CommRingCat.of O)) (gm : O →+* Ω), ξ ≫ s₀ = Spec.map (CommRingCat.ofHom gm) → ∀ (x : X) (a : O), gm a = 0 → (Spec.preimage (X.fromSpecStalk x ≫ s₀)).hom a = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.germ_vanish_of_generic_dominated | exact GlobalTheory.CompanionTheory.Ggeo.germ_vanish_of_generic_dominated | (intros; apply GlobalTheory.CompanionTheory.Ggeo.germ_vanish_of_generic_dominated <;> assumption)
end _root_.GlobalTheory.T
