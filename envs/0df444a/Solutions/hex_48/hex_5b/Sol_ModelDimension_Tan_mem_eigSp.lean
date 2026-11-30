-- Prove2me | solution 1 for ModelDimension.Tan.mem_eigSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:40:24.042995+00:00
-- url     : https://prove2.me/submissions/967e4d53-1334-4a93-a8f2-d0951c54437a

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]
namespace ModelDimension.Tan
theorem _root_.solution {Li : Type} [AddCommGroup Li] [Module F Li] {O : Type} [CommRing O]
    (ρ : O →+* Module.End F Li) (σ : O →+* F) (w : Li) : w ∈ eigSp ρ σ ↔ ∀ a, ρ a w = σ a • w := by
  simp [eigSp, Submodule.mem_iInf, sub_eq_zero]
end ModelDimension.Tan
