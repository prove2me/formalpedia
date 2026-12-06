-- Prove2me | solution 2 for GlobalTheory.T.holomorphic_uniformization_diff_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:31.737327+00:00
-- url     : https://prove2.me/submissions/2532ed76-ef24-4b46-bf6f-e5e90c881b59

import Mathlib
import Definitions.hex_9d.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUnique
import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ContinuousOnValue
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_1f.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUniqueStatement
import Theorems.hex_60.hex_5a.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_eq_of_isDiff_of_not_isTangent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (L : LB A.left) (g : ℕ) (u : HolUnif A L g), SmoothOfRelativeDimension g A.hom → ConnectedSpace A.left → ∀ (v : epsR ℂ ⟶ A), ¬ IsTangent v → ∀ (w w' : Fin g → ℂ), u.IsDiff w v → u.IsDiff w' v → w = w' := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.DualFibre.eq_of_isDiff_of_not_isTangent | exact GlobalTheory.CompanionTheory.Ggeo.DualFibre.eq_of_isDiff_of_not_isTangent | (intros; apply GlobalTheory.CompanionTheory.Ggeo.DualFibre.eq_of_isDiff_of_not_isTangent <;> assumption)
end _root_.GlobalTheory.T
