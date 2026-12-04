-- Prove2me | solution 1 for GlobalTheory.T.abelianScheme_endomorphism_finite_of_geometric_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:48:39.370106+00:00
-- url     : https://prove2.me/submissions/b26af2be-8fa0-40a3-9faa-0a3af93f8c51

import Mathlib
import Definitions.hex_0c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeEndomorphismFiniteOfGeometricFibres
import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_7c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeEndomorphismFiniteOfGeometricFibresStatement
import Theorems.hex_16.hex_c8.Thm_GlobalTheory_AbEnd_isFinite_of_isFinite_geomFibres
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A], IsAbelianScheme A → ∀ (φ : A ⟶ A),
    (∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ S), IsFinite ((Over.pullback t).map φ).left) →
    IsFinite φ.left := by
  first | (exact @GlobalTheory.AbEnd.isFinite_of_isFinite_geomFibres) | (exact GlobalTheory.AbEnd.isFinite_of_isFinite_geomFibres) | (intros; apply GlobalTheory.AbEnd.isFinite_of_isFinite_geomFibres <;> assumption)
end _root_.GlobalTheory.T
