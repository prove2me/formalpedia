-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SmoothChange.formallySmooth_of_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:44:09.988772+00:00
-- url     : https://prove2.me/submissions/149e9ee6-cf3a-4b3b-8d7e-912685f0a258

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_82.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsCompatibleAlongMap
import Theorems.hex_19.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_isLocalization_of_mem_iff
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SmoothChange
variable {Ω : Type} [Field Ω] [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.SmoothChange
theorem _root_.solution (C L : Subalgebra ℚ Ω) (hCL : C ≤ L) (P : Ideal C) [P.IsPrime]
    (h : ∀ a : Ω, a ∈ L ↔ ∃ s : C, s ∉ P ∧ (s : Ω) * a ∈ C) [Algebra.FormallySmooth ℚ C] :
    Algebra.FormallySmooth ℚ L := by
  letI : Algebra C L := (Subalgebra.inclusion hCL).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization.AtPrime L P := isLocalization_of_mem_iff C L hCL P h
  haveI : Algebra.FormallySmooth C L := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  exact Algebra.FormallySmooth.comp ℚ C L
end GlobalTheory.CompanionTheory.Ar.SmoothChange
