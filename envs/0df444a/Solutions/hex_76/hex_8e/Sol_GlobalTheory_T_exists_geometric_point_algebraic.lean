-- Prove2me | solution 1 for GlobalTheory.T.exists_geometric_point_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:24:35.886351+00:00
-- url     : https://prove2.me/submissions/31ea5fa2-77e1-4d3e-b62b-0a835d69ed00

import Mathlib
import Definitions.hex_c7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricPointAlgebraic
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_15.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeometricPointAlgebraicStatement
import Theorems.hex_18.hex_cd.Thm_GlobalTheory_exists_algebraic_point_of_fiber


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] {B : Scheme.{0}} (f : Sp A ⟶ B) [LocallyOfFiniteType f] (x : Sp A) (K' : Type) [Field K']
    [IsAlgClosed K'] (ι : B.residueField (f x) →+* K'),
    ∃ ψ₁ : A →+* K', spMap ψ₁ ≫ f = spMap ι ≫ B.fromSpecResidueField (f x) ∧
      ∀ r, @IsAlgebraic (B.residueField (f x)) K' _ _ ι.toAlgebra (ψ₁ r) := by
  first | exact @GlobalTheory.exists_algebraic_point_of_fiber | exact GlobalTheory.exists_algebraic_point_of_fiber | (intros; apply GlobalTheory.exists_algebraic_point_of_fiber <;> assumption)
end _root_.GlobalTheory.T
