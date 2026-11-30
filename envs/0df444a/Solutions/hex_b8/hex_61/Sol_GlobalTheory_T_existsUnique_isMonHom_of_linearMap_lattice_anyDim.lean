-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_isMonHom_of_linearMap_lattice_anyDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:17:24.115267+00:00
-- url     : https://prove2.me/submissions/db5db459-5a62-4829-9f60-b5ea9ca47e44

import Mathlib
import Definitions.hex_c5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueIsMonHomOfLinearMapLatticeAnyDim
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueIsMonHomOfLinearMapLatticeAnyDimStatement
import Theorems.hex_37.hex_35.Thm_GlobalTheory_existsUnique_isMonHom_of_map_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ThetaUnifAV → ∀ (P P' : Out.PolAV (Sp ℂ)) (L : LB P.A.left) (L' : LB P'.A.left) (u : HolUnif P.A L P.g) (u' : HolUnif P'.A L' P'.g) (F : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P'.g → ℂ)), (∀ z ∈ u.Λ, F z ∈ u'.Λ) → ∃! f : P.A ⟶ P'.A, IsMonHom f ∧ ∀ z, u'.ex (F z) = u.ex z ≫ f := by
  first | exact @GlobalTheory.existsUnique_isMonHom_of_map_lattice | exact GlobalTheory.existsUnique_isMonHom_of_map_lattice | (intros; apply GlobalTheory.existsUnique_isMonHom_of_map_lattice <;> assumption)
end _root_.GlobalTheory.T
