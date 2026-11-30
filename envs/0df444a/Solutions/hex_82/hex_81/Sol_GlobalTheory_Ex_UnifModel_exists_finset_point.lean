-- Prove2me | solution 1 for GlobalTheory.Ex.UnifModel.exists_finset_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:40.13524+00:00
-- url     : https://prove2.me/submissions/c182a030-0deb-4910-988e-c78dd16999a1

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFinsetFactor
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Theorems.hex_44.hex_bf.Thm_GlobalTheory_PointDescentFactorization_point_descends
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnifModel
namespace GlobalTheory.Ex.UnifModel
theorem _root_.solution {Ω : Type} [Field Ω] {X : Scheme.{0}} (p : X ⟶ Sp ℚ) [LocallyOfFiniteType p]
    (a : Sp Ω ⟶ X) : ∃ s : Finset Ω, ∀ (k : Type) [Field k] (β : k →+* Ω), (s : Set Ω) ⊆ Set.range β →
      ∃ b : Sp k ⟶ X, spMap β ≫ b = a := by
  first
  | (rename_i h_1 h_4; revert Ω h_1 X p h_4 a; exact @_root_.GlobalTheory.PointDescentFactorization.point_descends)
  | exact @_root_.GlobalTheory.PointDescentFactorization.point_descends
  | exact _root_.GlobalTheory.PointDescentFactorization.point_descends
  | (apply _root_.GlobalTheory.PointDescentFactorization.point_descends <;> assumption)
  | (intros; apply _root_.GlobalTheory.PointDescentFactorization.point_descends <;> assumption)
  | (intros; apply @_root_.GlobalTheory.PointDescentFactorization.point_descends <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.PointDescentFactorization.point_descends ..)
end GlobalTheory.Ex.UnifModel
