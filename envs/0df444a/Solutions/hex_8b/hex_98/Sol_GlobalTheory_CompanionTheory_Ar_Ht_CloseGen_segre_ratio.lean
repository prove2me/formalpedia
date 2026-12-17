-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.CloseGen.segre_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:38.826344+00:00
-- url     : https://prove2.me/submissions/7dfca645-be9c-4202-87d1-7b1a13b53c09

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_26.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPoint
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_a8.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldRatioGenerators
import Definitions.hex_3c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginRootIndexBound
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_60.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringCoordRatioValueStatement
import Definitions.hex_16.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueScalingByMonomialStatement
import Definitions.hex_73.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringChartPointStatement
import Definitions.hex_01.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalSubringPointStatement
import Definitions.hex_f8.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompare
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.CloseGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S S₀ : Finset ℕ}
  {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {K K₀ : Type} [Fintype K] [Fintype K₀] {J : K → Type} {J₀ : K₀ → Type}
  [∀ k, Fintype (J k)] [∀ k, Fintype (J₀ k)] {y : (Σ k, J k) → Ω} {y₀ : (Σ k, J₀ k) → Ω₀}
namespace GlobalTheory.CompanionTheory.Ar.Ht.CloseGen
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} {Ω F : Type} [Field Ω] [Field F] (θ : Ω →+* F)
    (A : Subring F) (y : (Σ k, J k) → Ω) (c : (k : K) → J k)
    (h : ∀ k (a : J k), θ (y ⟨k, a⟩ / y ⟨k, c k⟩) ∈ A) (c' : (k : K) → J k) :
    θ ((∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩) ∈ A := by
  rw [← Finset.prod_div_distrib, map_prod]
  exact prod_mem fun k _ => h k _
end GlobalTheory.CompanionTheory.Ar.Ht.CloseGen
