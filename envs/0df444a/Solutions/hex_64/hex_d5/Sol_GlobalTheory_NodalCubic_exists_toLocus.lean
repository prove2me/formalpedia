-- Prove2me | solution 1 for GlobalTheory.NodalCubic.exists_toLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:13:05.570868+00:00
-- url     : https://prove2.me/submissions/89004540-67dd-46c6-8641-f4f24f8cc352

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_b9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonsingularIffNodal
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_24.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RangeSubsetOfForallField
import Theorems.hex_b6.hex_d6.Thm_GlobalTheory_NodalCubic_paramHom_toSpec
import Theorems.hex_15.hex_39.Thm_GlobalTheory_NodalCubic_comp_paramHom
import Theorems.hex_12.hex_e5.Thm_GlobalTheory_NodalCubic_exists_over_point
import Theorems.hex_3d.hex_13.Thm_GlobalTheory_NodalCubic_range_subset_of_forall_field
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_NodalCubic_nonsingular_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NodalCubic
open GlobalTheory.WeierstrassCurve
variable (K : Type) [Field K]
variable {K}
variable (U : (scheme (node K)).Opens)
  (hU : ∀ (k : Type) [Field k] (ρ : K →+* k) (P : Fin 3 → k)
    (h : IsUnimodularSol ((node K).map ρ) P),
    ⊤ ≤ ptHom (node K) ρ P h ⁻¹ᵁ U ↔ ((node K).map ρ).toProjective.Nonsingular P)
include hU
namespace GlobalTheory.NodalCubic
theorem _root_.solution : ∃ f : splitTorus (Spec (.of K)) ℤ ⟶ Over.mk (U.ι ≫ toSpec (node K)),
    f.left ≫ U.ι = paramHom K := by
  have h : Set.range (paramHom K) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    refine range_subset_of_forall_field _ _ fun k _ x => ?_
    obtain ⟨ρ, y, rfl⟩ := exists_over_point x
    rw [comp_paramHom, hU, node_map]
    exact (nonsingular_points k).1 _
  have e := IsOpenImmersion.lift_fac U.ι (paramHom K) h
  refine ⟨Over.homMk (IsOpenImmersion.lift U.ι (paramHom K) h) ?_, e⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (paramHom_toSpec K))
end GlobalTheory.NodalCubic
