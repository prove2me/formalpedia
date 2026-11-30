-- Prove2me | solution 1 for GlobalTheory.TorsFrameInt.exists_unit_gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:32:55.918523+00:00
-- url     : https://prove2.me/submissions/c29a386e-645b-497a-8c82-6b031b636708

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TorsFrameInt
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {X H : Scheme.{0}} {M : LB H}
  {K : Type} [Fintype K]
namespace GlobalTheory.TorsFrameInt
theorem _root_.solution {A C : Type} [CommRing A] [CommRing C] (σ : A →+* C) (z : Sp C) {Y : Scheme.{0}} (g : Sp A ⟶ Y)
    (U : Y.Opens) (ht : ⊤ ≤ g ⁻¹ᵁ U) (a : Γ(Y, U)ˣ) :
    ∃ v : Aˣ, toStkA z (σ v.val) = (gm (spMap σ ≫ g) z U a).val := by
  have hu : IsUnit (valR g U a.val) := by
    rw [GlobalTheory.Points.valR_eq g _ ht]; exact (Units.isUnit _).map _
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, ← GlobalTheory.Points.valR_spMap_comp σ g U ht a.val]
  exact toStkA_valR (spMap σ ≫ g) U z (fun y _ => ht (show spMap σ y ∈ (⊤ : (Sp A).Opens) from trivial)) a
end GlobalTheory.TorsFrameInt
