-- Prove2me | solution 1 for GlobalTheory.T.coords_product_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:41:31.406439+00:00
-- url     : https://prove2.me/submissions/36ffbc3b-3af7-442d-a3ab-e8e3822a740f

import Mathlib
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9a.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinementStatement
import Theorems.hex_50.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_coordTie_add_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (o : Type) [CommRing o] [Algebra o Ω] (κ κ' : Type) (x : κ → Ω) (s : κ' → Ω), CoordTie o ξ x → (∀ p : Cpt ξ, ∃ i, InChart ξ s i p) → [Finite κ] → [Finite κ'] → ∃ n : ℕ, CoordTie o ξ fun q : (Fin n → κ) × κ × κ' => (∏ a, x (q.1 a)) * x q.2.1 * s q.2.2 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.coordTie_add_block | exact GlobalTheory.CompanionTheory.Ar.coordTie_add_block | (intros; apply GlobalTheory.CompanionTheory.Ar.coordTie_add_block <;> assumption)
end _root_.GlobalTheory.T
