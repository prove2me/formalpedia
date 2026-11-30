-- Prove2me | solution 1 for GlobalTheory.CM.TenDim.exists_isLieBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:54:32.710357+00:00
-- url     : https://prove2.me/submissions/f99e88be-8ef3-4378-af22-e9af2d1c0fb1

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmTensorSmoothOfRelativeDimension
import Theorems.hex_26.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_basis_of_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TenDim
namespace GlobalTheory.CM.TenDim
theorem _root_.solution {k : Type} [Field k] (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G] {n : ℕ}
    (h : SmoothOfRelativeDimension n G.hom) : ∃ v : Fin n → (epsR k ⟶ G), IsLieBasis v := by
  obtain ⟨x, hx⟩ := ObjDim.univChart_of_relativeDimension G h
  exact ⟨_, Chart.basis_of_chart hx⟩
end GlobalTheory.CM.TenDim
