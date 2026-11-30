-- Prove2me | solution 1 for GlobalTheory.T.exists_complexLinear_of_pure_types_finite_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:51.499537+00:00
-- url     : https://prove2.me/submissions/d41f0d2d-af8a-4a1d-9f3a-5ac0451ee678

import Mathlib
import Definitions.hex_aa.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexLinearOfPureTypesFiniteIndex
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_71.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexLinearOfPureTypesFiniteIndexStatement
import Theorems.hex_5b.hex_95.Thm_GlobalTheory_CompRat_exists_complex_linear_of_pure_types_of_index


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D D' : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ)) (P' : D'.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P) (hP' : IsPeriod D' ty P') (Φ : D.La ≃ₗ[𝓞 E] D'.La) (N : ℕ), 0 < N → (∀ v : D.La, N • v ∈ lat hP H.rt0 ⊔ lat hP (-H.rt0)) → (∀ a ∈ lat hP H.rt0, Φ a ∈ lat hP' H.rt0) → (∀ a ∈ lat hP (-H.rt0), Φ a ∈ lat hP' (-H.rt0)) → ∃ L : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ a, P' (Φ a) = L (P a) := by
  first | exact @GlobalTheory.CompRat.exists_complex_linear_of_pure_types_of_index | exact GlobalTheory.CompRat.exists_complex_linear_of_pure_types_of_index | (intros; apply GlobalTheory.CompRat.exists_complex_linear_of_pure_types_of_index <;> assumption)
end _root_.GlobalTheory.T
