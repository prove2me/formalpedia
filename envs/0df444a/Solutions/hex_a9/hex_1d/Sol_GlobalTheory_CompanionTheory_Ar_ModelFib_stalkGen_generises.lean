-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ModelFib.stalkGen_generises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T02:39:37.933567+00:00
-- url     : https://prove2.me/submissions/65833645-13ca-402f-b0b6-f0a8b6ec3f0f

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteDvrDominatingValuationStatement
import Definitions.hex_b6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricPowerFreeFunctorialStatement
import Definitions.hex_83.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PelUniformisedGeometricFreeStatement
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_5a.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_91.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelFibresPowerFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ModelFib
namespace GlobalTheory.CompanionTheory.Ar.ModelFib
theorem _root_.solution (X : Scheme.{0}) (z : X) [IsDomain (X.presheaf.stalk z)] (g : X) (hg : g ⤳ z) :
    stalkGen X z ⤳ g := by
  have h : g ∈ Set.range (X.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]; exact hg
  obtain ⟨q, rfl⟩ := h
  have hq : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.presheaf.stalk z)) ⤳ q :=
    (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  exact hq.map (X.fromSpecStalk z).continuous
end GlobalTheory.CompanionTheory.Ar.ModelFib
