-- Prove2me | solution 1 for GlobalTheory.T.regAt_noetherian_model_noetherian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:43:21.804376+00:00
-- url     : https://prove2.me/submissions/0738390c-6d9b-46ac-898f-779425fb22a1

import Mathlib
import Definitions.hex_8b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherian
import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Theorems.hex_cf.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_CoordNoeth_noetherian_of_coordTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (o : Type) [CommRing o] [IsNoetherianRing o] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω), CoordTie o ξ x → (∀ p : Cpt ξ, IsNoetherianRing (regAt ξ p)) ∧ ((∀ q : X, genPt ξ ⤳ q) → IsNoetherian X ∧ IsIntegral X) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.CoordNoeth.noetherian_of_coordTie | exact GlobalTheory.CompanionTheory.Ar.CoordNoeth.noetherian_of_coordTie | (intros; apply GlobalTheory.CompanionTheory.Ar.CoordNoeth.noetherian_of_coordTie <;> assumption)
end _root_.GlobalTheory.T
